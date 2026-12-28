import SFT.Orientation.FloorCoordReadT
import SFT.Orientation.KernelTerm
import SFT.Orientation.FloorCoordSign
import SFT.Orientation.FloorCoordForms

/-!
# The coordinates of the two floors as coordinates of the block data

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

**`GermConsts.hasCoords`**: the statement `GermConsts.HasCoords` for block data at the face follows from the relations for the parts of the variations and for the restrictions of the forms, and from the equation for the operators over the floors.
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

set_option maxHeartbeats 12800000 in
/-- **The coordinates of the floors are coordinates of the block data `𝔅` at the face.** The hypotheses are: the variations do not change the parameter of the gluing (`h0`); there is a vector on which `ρ` and the first coordinate are positive (`h1`); the parts of the variations (`pu`, `pv`) and the restrictions of the forms (`qu`, `qv`) are related to their coordinates on the floors, for the isomorphisms of the curves which lie over `f_u`, `f_v`; and for variations which are constant on the parts, the form `S (D w)` on each floor is the value of the operator of the floor (`hop`). In `pu`, `pv` it is known that every tangent vector is related to an element of the floor. -/
theorem GermConsts.hasCoords (𝔨 : GermConsts 𝔩 𝔫 hl hl') {𝒥 : Type} [Fintype 𝒥] {xb : 𝒥 → a.S.A.X.PObj.Level 1} (Tb : ∀ b, ChartTriv a (a.S.A.X.PObj.levelVal 1 (xb b))) {bv bu : 𝒥} (hyb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb b) ∈ a.S.A.X.PObj.smoothSet)
    (fv : Building.Iso v ((Tb bv).bld (a.S.A.X.PObj.levelVal 1 (xb bv)))) (fu : Building.Iso u ((Tb bu).bld (a.S.A.X.PObj.levelVal 1 (xb bu)))) (Su : CentreSetup a 𝔉 bp (hyb bu)) (Sv : CentreSetup a 𝔉 bp (hyb bv))
    (Iu : Building.Iso (bld Su.T.i.X.hB) ((Tb bu).bld (a.S.A.X.PObj.levelVal 1 (xb bu)))) (Iv : Building.Iso (bld Sv.T.i.X.hB) ((Tb bv).bld (a.S.A.X.PObj.levelVal 1 (xb bv))))
    (p : ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 x)) (pb : ∀ b, ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 (xb b))) {VV ZZ : Type} [NormedAddCommGroup VV] [NormedSpace ℝ VV] [CompleteSpace VV] [AddCommGroup ZZ] [Module ℝ ZZ] [TopologicalSpace ZZ] [T1Space ZZ]
    (𝔅 : BlockData VV ↥p.T ↥p.K (∀ b, ↥(pb b).T) (∀ b, ↥(pb b).K) ZZ) (S : ↥p.T →L[ℝ] ↥p.K)
    (nv : ∀ y, ¬ v.data.IsTrivialCyl y) (nu : ∀ y, ¬ u.data.IsTrivialCyl y)
    (h0 : ∀ w, (𝔩.sE (𝔣.tE p (𝔅.D w))).1 = 0) (h1 : ∃ t₀, 0 < 𝔅.ρ t₀ ∧ 0 < (𝔩.sE (𝔣.tE p t₀)).1)
    (pu : ∀ (εu : ((T.i.X.partLev true).cylPart.surf true).Iso Su.T.i.X.Srf) (hcu : CompatOn εu ((T.i.X.partLev true).cylPart.sys true) (endSystem δ Su.T.i.X.hB)) (ru : ℝ)
      (hau : ∀ z ∉ ((T.i.X.partLev true).cylPart.sys true).pts, T.i.X.B.a (T.i.X.floorPart.val true ((T.i.X.partLev true).cylPart.val true z)) = Su.T.i.X.B.a (εu.φ z) + (fun _ => ru) z)
      (huu : ∀ z ∉ ((T.i.X.partLev true).cylPart.sys true).pts, T.i.X.B.u (T.i.X.floorPart.val true ((T.i.X.partLev true).cylPart.val true z)) = Su.T.i.X.B.u (εu.φ z)),
      (∀ y z, εu.φ z = (fu.trans Iu.symm).φ.φ y → 𝔠.Φ.φ.φ (Building.joinUpp hv hu M y) = T.i.X.floorPart.val true ((T.i.X.partLev true).cylPart.val true z)) →
        (∀ t, ∃ y, 𝔩.ReadT true Su hcu hau huu (pb bu) y t) → ∀ w, 𝔩.ReadT true Su hcu hau huu (pb bu) (𝔩.sE (𝔣.tE p (𝔅.D w))).2.1 (𝔅.Dp w bu))
    (pv : ∀ (εv : ((T.i.X.partLev false).cylPart.surf true).Iso Sv.T.i.X.Srf) (hcv : CompatOn εv ((T.i.X.partLev false).cylPart.sys true) (endSystem δ Sv.T.i.X.hB)) (rv : ℝ)
      (hav : ∀ z ∉ ((T.i.X.partLev false).cylPart.sys true).pts, T.i.X.B.a (T.i.X.floorPart.val false ((T.i.X.partLev false).cylPart.val true z)) = Sv.T.i.X.B.a (εv.φ z) + (fun _ => rv) z)
      (huv : ∀ z ∉ ((T.i.X.partLev false).cylPart.sys true).pts, T.i.X.B.u (T.i.X.floorPart.val false ((T.i.X.partLev false).cylPart.val true z)) = Sv.T.i.X.B.u (εv.φ z)),
      (∀ y z, εv.φ z = (fv.trans Iv.symm).φ.φ y → 𝔠.Φ.φ.φ (Building.joinLow hv hu M y) = T.i.X.floorPart.val false ((T.i.X.partLev false).cylPart.val true z)) →
        (∀ t, ∃ y, 𝔩.ReadT false Sv hcv hav huv (pb bv) y t) → ∀ w, 𝔩.ReadT false Sv hcv hav huv (pb bv) (𝔩.sE (𝔣.tE p (𝔅.D w))).2.2 (𝔅.Dp w bv))
    (qu : ∀ εu : ((T.i.X.partLev true).cylPart.surf true).Iso Su.T.i.X.Srf, (∀ y z, εu.φ z = (fu.trans Iu.symm).φ.φ y → 𝔠.Φ.φ.φ (Building.joinUpp hv hu M y) = T.i.X.floorPart.val true ((T.i.X.partLev true).cylPart.val true z)) → CompatOn εu ((T.i.X.partLev true).cylPart.sys true) (endSystem δ Su.T.i.X.hB) →
      ∀ f, Su.FloorReadK 𝔣.𝒜 𝔠.map true εu (pb bu) (twoFloorsF 𝔣.𝒜 𝔠.map (𝔣.tF p f)).2.1 (𝔅.np f bu))
    (qv : ∀ εv : ((T.i.X.partLev false).cylPart.surf true).Iso Sv.T.i.X.Srf, (∀ y z, εv.φ z = (fv.trans Iv.symm).φ.φ y → 𝔠.Φ.φ.φ (Building.joinLow hv hu M y) = T.i.X.floorPart.val false ((T.i.X.partLev false).cylPart.val true z)) → CompatOn εv ((T.i.X.partLev false).cylPart.sys true) (endSystem δ Sv.T.i.X.hB) →
      ∀ f, Sv.FloorReadK 𝔣.𝒜 𝔠.map false εv (pb bv) (twoFloorsF 𝔣.𝒜 𝔠.map (𝔣.tF p f)).2.2 (𝔅.np f bv))
    (hop : ∀ w, 𝔅.Dp w = 0 → (twoFloorsF 𝔣.𝒜 𝔠.map (𝔣.tF p (S (𝔅.D w)))).2.1 = (partSplit 𝔠.ends 𝔩.pt 𝔩.div true (𝔩.b true)).op.1 (𝔩.sE (𝔣.tE p (𝔅.D w))).2.1 ∧
      (twoFloorsF 𝔣.𝒜 𝔠.map (𝔣.tF p (S (𝔅.D w)))).2.2 = (partSplit 𝔠.ends 𝔩.pt 𝔩.div false (𝔩.b false)).op.1 (𝔩.sE (𝔣.tE p (𝔅.D w))).2.2) :
    𝔨.HasCoords Tb hyb fv fu Su Sv Iu Iv p pb 𝔅 S := by
  unfold GermConsts.HasCoords
  intro εu hcu ru hau huu εv hcv rv hav huv ou ov C D C' D' _ _ _ _ _ _ _ _ _ _ _ _ Cu Cv Au Gu Av Gv a1 a2 a3 b1 b2 b3
  have su := special_of_over (Building.agree_joinUpp hv hu M) nu (Building.Iso.refl (bld T.i.X.hB)) 𝔠.Φ (fu.trans Iu.symm) ou
  have sv := special_of_over (Building.agree_joinLow hv hu M) nv (Building.Iso.refl (bld T.i.X.hB)) 𝔠.Φ (fv.trans Iv.symm) ov
  have uGu := 𝔣.readK_unique hcu (p := pb bu)
  have uGv := 𝔣.readK_unique hcv (p := pb bv)
  have xu : ∀ t, ∃ y, 𝔩.ReadT true Su hcu hau huu (pb bu) y t := fun t => ⟨Au.symm (t, 0), Eq.subst (motive := fun z => 𝔩.ReadT true Su hcu hau huu (pb bu) (Au.symm (t, 0)) z) (congrArg Prod.fst (Au.apply_symm_apply (t, 0))) (a1 _)⟩
  have xv : ∀ t, ∃ y, 𝔩.ReadT false Sv hcv hav huv (pb bv) y t := fun t => ⟨Av.symm (t, 0), Eq.subst (motive := fun z => 𝔩.ReadT false Sv hcv hav huv (pb bv) (Av.symm (t, 0)) z) (congrArg Prod.fst (Av.apply_symm_apply (t, 0))) (b1 _)⟩
  have uAu := GermFloors.ReadT.unique (𝔩 := 𝔩) (i := true) (Sb := Su) (hc := hcu) (ha := hau) (huu := huu) (p := pb bu) su
  have uAv := GermFloors.ReadT.unique (𝔩 := 𝔩) (i := false) (Sb := Sv) (hc := hcv) (ha := hav) (huu := huv) (p := pb bv) sv
  refine Exists.elim h1 fun t₀ h1 => ?_
  have K := BlockData.exists_isFloorCoord_of_op (V := VV) (T := ↥p.T) (K := ↥p.K) (Z := ZZ) (B := 𝒥) (X := fun b => ↥(pb b).T) (W := fun b => ↥(pb b).K) (EE := (KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) (FF := ((mapBundle 𝔣.𝒜 𝔠.map).sp 2 le_rfl) 0) (L₂ := PartKer 𝔩.D₀ 𝔩.𝒲 true (𝔩.b true)) (L₁ := PartKer 𝔩.D₀ 𝔩.𝒲 false (𝔩.b false)) (F₂ := PartForm 𝔣.𝒜 𝔠.map true) (F₁ := PartForm 𝔣.𝒜 𝔠.map false) (C := C) (D := D) (C' := C') (D' := D')
    (R₂ := fun x t => Su.FloorReadT (𝒪 := 𝔠.orb) 𝔣.𝒜 𝔠.map 𝔩.D₀ true (partVar 𝔩.pt 𝔩.div true) (pts_part T.i.X.floorPart pts_subset_markedB true) (𝔩.b true) hcu hau huu (pb bu) x t) (R₁ := fun x t => Sv.FloorReadT (𝒪 := 𝔠.orb) 𝔣.𝒜 𝔠.map 𝔩.D₀ false (partVar 𝔩.pt 𝔩.div false) (pts_part T.i.X.floorPart pts_subset_markedB false) (𝔩.b false) hcv hav huv (pb bv) x t)
    (Q₂ := fun f k => Su.FloorReadK 𝔣.𝒜 𝔠.map true εu (pb bu) f k) (Q₁ := fun f k => Sv.FloorReadK 𝔣.𝒜 𝔠.map false εv (pb bv) f k)
  kernel_app (@K) 𝔅 (𝔣.tE p) (𝔣.tF p) 𝔩.sE (twoFloorsF 𝔣.𝒜 𝔠.map) Au Gu Av Gv Cu Cv S a1 b1 a2 b2 uAu uAv uGu uGv h0 (pu εu hcu ru hau huu ou xu) (pv εv hcv rv hav huv ov xv) (qu εu ou hcu) (qv εv ov hcv) (fun y => (partSplit 𝔠.ends 𝔩.pt 𝔩.div true (𝔩.b true)).op.1 y) (fun y => (𝔨.s true).op.1 y) (fun y => (partSplit 𝔠.ends 𝔩.pt 𝔩.div false (𝔩.b false)).op.1 y) (fun y => (𝔨.s false).op.1 y) (𝔨.s_op true) (𝔨.s_op false) a3 b3 hop t₀ h1.1 h1.2

end Frame

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["hasCoords"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
