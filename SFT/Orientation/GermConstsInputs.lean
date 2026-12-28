import SFT.Orientation.BreakInputsFloors
import SFT.Orientation.GermPoint
import SFT.Orientation.GermConsts
import SFT.Orientation.GermBlockInputs

/-!
# The inputs of the sign rule with the constants of the necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

* `FloorConsts.rowPart`, `FloorConsts.partOr`, `FloorConsts.floorOr`: the operators of the two floors with the constants of the necks, and their orientations.
* **`GermPoint.blockInputs_consts`**: `GermPoint.blockInputs` for the operators and splittings of `GermConsts`. Hypotheses are (2) the path from the building to the point `y`, (6) the sign of the necks, (7) the decomposition of the floors into curves and trivial cylinders, (8) the coordinates of the block data, and (9) the sign of the words.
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
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : a.S.A.Obj} {T : ChartTriv a x} {𝔠 : GermChart T 𝔉 hv hu M d d'} {hx : x ∈ a.S.A.X.PObj.smoothSet} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F}


variable {𝔣 : GermFace 𝔠 hx hF} [DecidableEq (Pr T.i.X.B)] {hX : a.S.A.X.PObj.IsTame} {hft : a.S.A.B.IsScFredholmSectionTame a.F} {hsec : a.S.A.B.HasScPlusSectionsThrough}
  {A₀ B₀ : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] {𝒮 : Stab ((KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) (((mapBundle 𝔣.𝒜 𝔠.map).sp 2 le_rfl) 0) A₀ B₀} {h𝒮 : 𝒮.Good 𝔣.L}
  {κ : Type} {w : κ → GlPar T.i.X} {𝒢 : GluedMaps (agrees_cen T.i.X) κ} {yv : GlPar T.i.X → (KSrc T.i.X 𝔣.𝒜 𝔠.map) 2} {N : Set a.S.A.Obj}
  [IsEmpty (FloorNode T.i.X.B)] [∀ i, Unique {k // T.i.X.isUpper k = i}]
variable {VV EB FB ZZ : Type} {𝒥 : Type} [Fintype 𝒥] {XX WW : 𝒥 → Type} [NormedAddCommGroup VV] [NormedSpace ℝ VV] [CompleteSpace VV] [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB] [NormedAddCommGroup FB] [NormedSpace ℝ FB] [CompleteSpace FB]
  [∀ b, NormedAddCommGroup (XX b)] [∀ b, NormedSpace ℝ (XX b)] [∀ b, CompleteSpace (XX b)] [∀ b, NormedAddCommGroup (WW b)] [∀ b, NormedSpace ℝ (WW b)] [∀ b, CompleteSpace (WW b)] [AddCommGroup ZZ] [Module ℝ ZZ] [TopologicalSpace ZZ] [T1Space ZZ]
  {bv bu : 𝒥} {𝔅 : BlockData VV EB FB (∀ b, XX b) (∀ b, WW b) ZZ} {T₀ : FredholmOp EB FB} {Tu : FredholmOp (XX bu) (WW bu)} {Tv : FredholmOp (XX bv) (WW bv)} {ox : Orientation.Or T₀} {ou : Orientation.Or Tu} {ov : Orientation.Or Tv} {r : ℚ}
  {CC DD CC' DD' : Type} [NormedAddCommGroup CC] [NormedSpace ℝ CC] [CompleteSpace CC] [NormedAddCommGroup DD] [NormedSpace ℝ DD] [CompleteSpace DD] [NormedAddCommGroup CC'] [NormedSpace ℝ CC'] [CompleteSpace CC'] [NormedAddCommGroup DD'] [NormedSpace ℝ DD'] [CompleteSpace DD']

set_option maxHeartbeats 3200000

namespace FloorConsts

/-- The operator on the sections of the part `i` with the constants of the necks. -/
abbrev rowPart {𝔣 : GermFace 𝔠 hx hF} {𝔩 : GermFloors 𝔣} {𝔫 : GermNeck 𝔠 𝔣.𝒜} {l : ∀ i, List (T.i.X.floorPart.sys i).Γ} {hl : ∀ i, (l i).Nodup} {hl' : ∀ i y, y ∈ l i} (𝔨 : GermConsts 𝔩 𝔫 hl hl') (i : Bool) :=
  rowOp (𝔨.c i) (floorSec 𝔣.𝒜 (T.i.X.floorPart.restr_map 𝔠.map i) (T.i.X.floorPart.orbits (𝔠.𝒪.ofEq (endSystem_free_eq T.i.X)) i).hasOrbitEnds (le_refl 2) 0)

/-- Its orientation: that of the operator on the sections, with the orientation of the constants. -/
abbrev partOr {𝔣 : GermFace 𝔠 hx hF} {𝔩 : GermFloors 𝔣} {𝔫 : GermNeck 𝔠 𝔣.𝒜} {l : ∀ i, List (T.i.X.floorPart.sys i).Γ} {hl : ∀ i, (l i).Nodup} {hl' : ∀ i y, y ∈ l i} (𝔨 : GermConsts 𝔩 𝔫 hl hl') (i : Bool) : Orientation.Or (rowPart 𝔨 i) :=
  extOr (𝔨.ext i) (mapOr 𝔣.𝒜 (T.i.X.floorPart.restr_map 𝔠.map i) (le_refl 2) (𝔠.orb_uses i) (hl i) (hl' i)) (cstsOr 𝔫.loops_eq 𝔫.zero_notMem)

/-- The conditions at points are transversal on each floor. -/
theorem trans_part (𝒜 : Ambient J (emC T.i.X.L)) (h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u) (i : Bool) : (T.i.X.partCon 𝒜 i).IsTransversal (emC T.i.X.L) (fun y => T.i.X.B.a (T.i.X.floorPart.val i y)) fun y => T.i.X.B.u (T.i.X.floorPart.val i y) :=
  (T.i.X.pointCon 𝒜).isTransversal_restr 𝒜 h T.i.X.floorPart T.i.X.mem_floorPart (T.i.X.pointCon_isTransversal 𝒜 h) i

/-- The orientation of the operator of the floor `i`, with the shift, the variations and the constraints. -/
abbrev floorOr {𝔣 : GermFace 𝔠 hx hF} {𝔩 : GermFloors 𝔣} {𝔫 : GermNeck 𝔠 𝔣.𝒜} {l : ∀ i, List (T.i.X.floorPart.sys i).Γ} {hl : ∀ i, (l i).Nodup} {hl' : ∀ i y, y ∈ l i} (𝔨 : GermConsts 𝔩 𝔫 hl hl') (i : Bool) : Orientation.Or (𝔨.s i).op :=
  Orientation.levelOr (𝔨.s i) Orientation.lineK (Orientation.constrOr _ _ (Orientation.sumK (vcx (partVar 𝔩.pt 𝔩.div i).rot_rot) (vcx (partRot_sq (T.i.X.floorPart.restr_ends 𝔠.ends i) (T.i.X.floorPart.choice 𝔩.D₀ i) fun x => ¬T.i.X.floorIface i x))) ((T.i.X.partCon 𝔣.𝒜 i).conOr (trans_part 𝔣.𝒜 𝔠.map i)) (partOr 𝔨 i))

end FloorConsts


/-- **The inputs of the sign rule from one point near the face, with the constants of the necks.** The operators of the floors, their splittings and orientations are those of `𝔨`. -/
theorem GermPoint.blockInputs_consts {k : κ} (𝔭 : GermPoint 𝔣 hX hft hsec 𝒮 h𝒮 w 𝒢 yv N k) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (𝔩 : GermFloors 𝔣) (hpos : ∀ l, 0 < (T.pt (𝔭.γ (pt1 𝔭.t))).1.1.1 l)
    {𝔫 : GermNeck 𝔠 𝔣.𝒜} {l : ∀ i, List (T.i.X.floorPart.sys i).Γ} {hl : ∀ i, (l i).Nodup} {hl' : ∀ i y, y ∈ l i} (𝔨 : GermConsts 𝔩 𝔫 hl hl')
    {Pm : ℕ → Prop} {Pp : ∀ hA : (dShift 𝔣.f 𝔣.Fch.r 𝔣.Fch.𝓜 (𝔭.z (pt1 𝔭.t))).IsFredholm, PathNear 𝔭.fd.totA 𝔭.fd.totG 𝔣.L (SFT.Orientation.prodOp (𝔭.fd.resOp hA) 𝔭.fd.isoOp) → Prop}
    -- (2) the path from the building to `y`
    {t : EB ≃L[ℝ] (KSrc T.i.X 𝔣.𝒜 𝔠.map) 0} {k' : FB ≃L[ℝ] ((mapBundle 𝔣.𝒜 𝔠.map).sp 2 le_rfl) 0}
    (h2 : ∃ (n : Orientation.Near t k' T₀ 𝔣.L) (hA : (dShift 𝔣.f 𝔣.Fch.r 𝔣.Fch.𝓜 (𝔭.z (pt1 𝔭.t))).IsFredholm) (hR : ChartTriv.FaceReads 𝔣.Fch 𝔣.hV 𝔭.hyT 𝔭.smooth 𝔭.hyN hF hA 𝔭.fd 𝔭.fd_p 𝔭.fd_q) (P : PathNear 𝔭.fd.totA 𝔭.fd.totG 𝔣.L (SFT.Orientation.prodOp (𝔭.fd.resOp hA) 𝔭.fd.isoOp)),
      Pp hA P ∧ P.map (Orientation.glue n ox) = Orientation.sumRay (Reads.ofOrx hR 𝔭.smooth hsec (𝔭.S.or ha hF hsec)) (Orientation.unitOr 𝔭.fd.isIso_isoOp))
    -- (6) the sign of the necks
    (h6 : ∀ (hA : (dShift 𝔣.f 𝔣.Fch.r 𝔣.Fch.𝓜 (𝔭.z (pt1 𝔭.t))).IsFredholm) (P : PathNear 𝔭.fd.totA 𝔭.fd.totG 𝔣.L (SFT.Orientation.prodOp (𝔭.fd.resOp hA) 𝔭.fd.isoOp)), Pp hA P →
      ∀ (hW : (endSystem δ 𝔭.S.T.i.X.hB).pts ⊆ 𝔭.S.T.i.X.B.special ∪ range (𝔭.S.glCon 𝔭.C 𝔭.cyl T.i.X.keptF_subset T.i.X.lev_keptF 0).pt) {k₁ : ℕ} (𝒱 : DomainVar 𝔭.S.T.i.X.Srf.j (𝔭.S.T.i.X.B.special ∪ range (𝔭.S.glCon 𝔭.C 𝔭.cyl T.i.X.keptF_subset T.i.X.lev_keptF 0).pt) (EuclideanSpace ℝ (Fin k₁)))
        {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] (c : ConstraintCut ((𝔭.S.glCon 𝔭.C 𝔭.cyl T.i.X.keptF_subset T.i.X.lev_keptF 0).conV 𝔭.S.𝒜 𝔭.S.h 𝔭.S.D₀ (le_refl 2) 0 (EuclideanSpace ℝ (Fin k₁))) X₁)
        (c' : ConstraintCut (conFree (V' := NeckVars T.i.X.𝓕 (T.pt (𝔭.γ (pt1 𝔭.t))).1) 𝔭.S.𝒜 𝔭.S.h 𝔭.S.D₀ (le_refl 2) 0 (𝔭.S.glCon 𝔭.C 𝔭.cyl T.i.X.keptF_subset T.i.X.lev_keptF 0) (𝔭.S.glFree 𝔭.C T.i.X.cylF T.i.X.cylF_subset)) X₂),
        ∃ m, Pm m ∧ 𝔭.S.NeckInput (C := 𝔭.C) (hc := 𝔭.cyl) (j := 0) (hW := hW) (p := fun _ => False) 𝒱 c c' (CentreSetup.faceTan 𝔣.Fch 𝔣.hV 𝔭.hyT 𝔭.hyN 𝔭.fd 𝔭.fd_p) (𝔨.s true) (𝔨.s false) (floorS 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish 𝔠.top 𝔩.sq) (twoFloorsF 𝔣.𝒜 𝔠.map)
          (β := (ChartTriv.faceData 𝔣.Fch 𝔣.hV 𝔭.hyT 𝔭.smooth 𝔭.hyN).param.fibre.trans ((ChartTriv.faceData 𝔣.Fch 𝔣.hV 𝔭.hyT 𝔭.smooth 𝔭.hyN).param.codEq 𝔭.fd 𝔭.fd_q)) P 𝔭.fd.isIso_isoOp (cstsOr 𝔫.loops_eq 𝔫.zero_notMem) (FloorConsts.partOr 𝔨 true) (FloorConsts.partOr 𝔨 false) m)
    -- (7) the curves and the trivial cylinders of the floors
    {Au : PartKer 𝔩.D₀ 𝔩.𝒲 true (𝔩.b true) ≃L[ℝ] (XX bu × CC)} {Gu : PartForm 𝔣.𝒜 𝔠.map true ≃L[ℝ] (WW bu × DD)} {Av : PartKer 𝔩.D₀ 𝔩.𝒲 false (𝔩.b false) ≃L[ℝ] (XX bv × CC')} {Gv : PartForm 𝔣.𝒜 𝔠.map false ≃L[ℝ] (WW bv × DD')} {Cu : FredholmOp CC DD} {Cv : FredholmOp CC' DD'}
    (nu : Orientation.Near Au Gu (𝔨.s true).op (Orientation.prodOp Tu Cu)) (nv : Orientation.Near Av Gv (𝔨.s false).op (Orientation.prodOp Tv Cv)) (iu : Orientation.IsIso Cu) (iv : Orientation.IsIso Cv) {ku kv : ℕ}
    (h₂ : Orientation.glue nu (FloorConsts.floorOr 𝔨 true) = Orientation.sgn ku (Orientation.sumRay ou (Orientation.unitOr iu)))
    (h₁ : Orientation.glue nv (FloorConsts.floorOr 𝔨 false) = Orientation.sgn kv (Orientation.sumRay ov (Orientation.unitOr iv)))
    -- (8) the coordinates of the block data
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hcoord : BlockData.IsFloorCoord (X := XX) (W := WW) (C := CC × CC') (D := DD × DD') 𝔅 bu bv (Orientation.faceE (t.trans (floorS 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish 𝔠.top 𝔩.sq)) Au Av) (Orientation.faceF (k'.trans (twoFloorsF 𝔣.𝒜 𝔠.map)) Gu Gv) T₀.1 (Orientation.prodOp Cu Cv).1 ρ₀)
    -- (9) the words
    (hr : ∀ m, Pm m → (-1 : ℚ) ^ (m + (ku + kv)) = r) : BlockInputs 𝔅 bu bv T₀ Tu Tv ox ou ov r :=
  𝔭.blockInputs ha 𝔩 hpos (pF := T.i.X.floorIface) (fun _ _ => Iff.rfl) 𝔨.S_zero (Rn := FloorConsts.rowPart 𝔨) (𝔨.s_eq true) (𝔨.s_eq false) rfl rfl 𝔨.op_eq 𝔨.ζ 𝔨.ζ_upp 𝔨.ζ_low (FloorConsts.trans_part 𝔣.𝒜 𝔠.map true) (FloorConsts.trans_part 𝔣.𝒜 𝔠.map false) 𝔨.ζ_or h2 h6 nu nv iu iv h₂ h₁ hρ₀ hcoord hr

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["rowPart", "partOr", "floorOr", "trans_part", "blockInputs_consts"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
