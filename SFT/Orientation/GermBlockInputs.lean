import SFT.Orientation.BreakInputsFloors
import SFT.Orientation.GermPoint
import SFT.Orientation.GermNeck

/-!
# The inputs of the sign rule from one point near a face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

* **`GermPoint.blockInputs`**: `BlockInputs` from one point `y` near the face with its data (`GermPoint`), the data of the two floors (`GermFloors`), and the operators of the floors with common constants at the interface.

Proved here are the sum of the two floors, the variations, the constraints and the levels. Hypotheses are, with the numbers of `BlockInputs`: (2) the path of operators from the building to `y` with the orientations; (6) the sign of the necks, for the paths with the property `Pp`, with an exponent `m` which has the property `Pm`; (7) the decomposition of the floors into curves and trivial cylinders; (8) the coordinates of the block data; (9) the sign for all exponents with the property `Pm`.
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
  [IsEmpty (FloorNode T.i.X.B)] [∀ i, Unique {k // T.i.X.isUpper k = i}] {pF : ∀ i, (T.i.X.floorPart.sys i).Γ → Prop} [∀ i, DecidablePred (pF i)]
  {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
variable {VV EB FB ZZ : Type} {𝒥 : Type} [Fintype 𝒥] {XX WW : 𝒥 → Type} [NormedAddCommGroup VV] [NormedSpace ℝ VV] [CompleteSpace VV] [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB] [NormedAddCommGroup FB] [NormedSpace ℝ FB] [CompleteSpace FB]
  [∀ b, NormedAddCommGroup (XX b)] [∀ b, NormedSpace ℝ (XX b)] [∀ b, CompleteSpace (XX b)] [∀ b, NormedAddCommGroup (WW b)] [∀ b, NormedSpace ℝ (WW b)] [∀ b, CompleteSpace (WW b)] [AddCommGroup ZZ] [Module ℝ ZZ] [TopologicalSpace ZZ] [T1Space ZZ]
  {bv bu : 𝒥} {𝔅 : BlockData VV EB FB (∀ b, XX b) (∀ b, WW b) ZZ} {T₀ : FredholmOp EB FB} {Tu : FredholmOp (XX bu) (WW bu)} {Tv : FredholmOp (XX bv) (WW bv)} {ox : Orientation.Or T₀} {ou : Orientation.Or Tu} {ov : Orientation.Or Tv} {r : ℚ}
  {CC DD CC' DD' : Type} [NormedAddCommGroup CC] [NormedSpace ℝ CC] [CompleteSpace CC] [NormedAddCommGroup DD] [NormedSpace ℝ DD] [CompleteSpace DD] [NormedAddCommGroup CC'] [NormedSpace ℝ CC'] [CompleteSpace CC'] [NormedAddCommGroup DD'] [NormedSpace ℝ DD'] [CompleteSpace DD']

set_option maxHeartbeats 3200000

/-- **The inputs of the sign rule from one point near the face.** `Tn i` are coordinates of the sections on the floor `i` with the constants `K` at the interface, `ζK` the coordinates of the constants, `Rn i` the operators and `s₂`, `s₁` the splittings by the shifts of the floors in these coordinates. -/
theorem GermPoint.blockInputs {k : κ} (𝔭 : GermPoint 𝔣 hX hft hsec 𝒮 h𝒮 w 𝒢 yv N k) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (𝔩 : GermFloors 𝔣) (hpos : ∀ l, 0 < (T.pt (𝔭.γ (pt1 𝔭.t))).1.1.1 l)
    -- the floors with common constants at the interface
    (hpF : ∀ i (y : (T.i.X.floorPart.sys i).Γ), pF i y ↔ T.i.X.floorPart.val i y.1 ∉ T.i.X.B.neg ∪ T.i.X.B.pos)
    {Tn : ∀ i, (PartSec 𝔣.𝒜 𝔠.map i × ({y // pF i y} → ℝ × ℝ)) ≃L[ℝ] (PartSec 𝔣.𝒜 𝔠.map i × K)} (hT0 : ∀ i v, (Tn i).symm (v, 0) = (v, 0)) {Rn : ∀ i, FredholmOp (PartSec 𝔣.𝒜 𝔠.map i × K) (PartForm 𝔣.𝒜 𝔠.map i)}
    {B₂ : (𝔩.𝒲.partV T.i.X.floorPart true × ({y // ¬pF true y} → ℝ × ℝ)) →L[ℝ] PartForm 𝔣.𝒜 𝔠.map true} {B₁ : (𝔩.𝒲.partV T.i.X.floorPart false × ({y // ¬pF false y} → ℝ × ℝ)) →L[ℝ] PartForm 𝔣.𝒜 𝔠.map false}
    {s₂ : ShiftSplit ((partCut Tn true (𝔩.b true)).op B₂ (Rn true)) ℝ (PartKer 𝔩.D₀ 𝔩.𝒲 true (𝔩.b true))} {s₁ : ShiftSplit ((partCut Tn false (𝔩.b false)).op B₁ (Rn false)) ℝ (PartKer 𝔩.D₀ 𝔩.𝒲 false (𝔩.b false))}
    (hs₂ : ∀ x, s₂.toE x = (((partSplit 𝔠.ends 𝔩.pt 𝔩.div true (𝔩.b true)).toE x).1 default, ((partSplit 𝔠.ends 𝔩.pt 𝔩.div true (𝔩.b true)).toE x).2)) (hs₁ : ∀ x, s₁.toE x = (((partSplit 𝔠.ends 𝔩.pt 𝔩.div false (𝔩.b false)).toE x).1 default, ((partSplit 𝔠.ends 𝔩.pt 𝔩.div false (𝔩.b false)).toE x).2))
    (hB₂ : B₂ = endVar 𝔣.𝒜 (T.i.X.floorPart.restr_map 𝔠.map true) (T.i.X.floorPart.restr_ends 𝔠.ends true) (T.i.X.floorPart.choice 𝔩.D₀ true) (le_refl 2) 0 (pF true) (partVar 𝔩.pt 𝔩.div true) (pts_part T.i.X.floorPart pts_subset_markedB true)) (hB₁ : B₁ = endVar 𝔣.𝒜 (T.i.X.floorPart.restr_map 𝔠.map false) (T.i.X.floorPart.restr_ends 𝔠.ends false) (T.i.X.floorPart.choice 𝔩.D₀ false) (le_refl 2) 0 (pF false) (partVar 𝔩.pt 𝔩.div false) (pts_part T.i.X.floorPart pts_subset_markedB false))
    (hRn : ∀ i v, (floorExt 𝔣.𝒜 (T.i.X.floorPart.restr_map 𝔠.map i) (T.i.X.floorPart.restr_ends 𝔠.ends i) (T.i.X.floorPart.choice 𝔩.D₀ i) (le_refl 2) 0 (pF i)).1 ((Tn i).symm v) = (Rn i).1 v)
    (ζK : K ≃L[ℝ] (IfacePair T.i.X.B → ℝ × ℝ))
    (hζ₂ : ∀ v z (y : {y // pF true y}), T.i.X.floorPart.val true y.1.1 = z.1.2 → ζK v.2 z = ((((Tn true).symm v).2 y).1, (((Tn true).symm v).2 y).2 * (T.i.X.floorPart.choice 𝔩.D₀ true y.1).A))
    (hζ₁ : ∀ v z (y : {y // pF false y}), T.i.X.floorPart.val false y.1.1 = z.1.1 → ζK v.2 z = ((((Tn false).symm v).2 y).1, (((Tn false).symm v).2 y).2 * (T.i.X.floorPart.choice 𝔩.D₀ false y.1).A))
    (ht₂ : ((T.i.X.partCon 𝔣.𝒜 true).IsTransversal (emC T.i.X.L) (fun y => T.i.X.B.a (T.i.X.floorPart.val true y)) fun y => T.i.X.B.u (T.i.X.floorPart.val true y))) (ht₁ : ((T.i.X.partCon 𝔣.𝒜 false).IsTransversal (emC T.i.X.L) (fun y => T.i.X.B.a (T.i.X.floorPart.val false y)) fun y => T.i.X.B.u (T.i.X.floorPart.val false y)))
    {κK : Orientation.Or (Orientation.zK K)} (hκ : Orientation.conjOr ζK (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (Orientation.zK_equiv ζK) κK = vcx (rotK_sq (IfacePair T.i.X.B)))
    {q₂ : Orientation.Or (Rn true)} {q₁ : Orientation.Or (Rn false)} {Pm : ℕ → Prop} {Pp : ∀ hA : (dShift 𝔣.f 𝔣.Fch.r 𝔣.Fch.𝓜 (𝔭.z (pt1 𝔭.t))).IsFredholm, PathNear 𝔭.fd.totA 𝔭.fd.totG 𝔣.L (SFT.Orientation.prodOp (𝔭.fd.resOp hA) 𝔭.fd.isoOp) → Prop}
    -- (2) the path from the building to `y`
    {t : EB ≃L[ℝ] (KSrc T.i.X 𝔣.𝒜 𝔠.map) 0} {k' : FB ≃L[ℝ] ((mapBundle 𝔣.𝒜 𝔠.map).sp 2 le_rfl) 0}
    (h2 : ∃ (n : Orientation.Near t k' T₀ 𝔣.L) (hA : (dShift 𝔣.f 𝔣.Fch.r 𝔣.Fch.𝓜 (𝔭.z (pt1 𝔭.t))).IsFredholm) (hR : ChartTriv.FaceReads 𝔣.Fch 𝔣.hV 𝔭.hyT 𝔭.smooth 𝔭.hyN hF hA 𝔭.fd 𝔭.fd_p 𝔭.fd_q) (P : PathNear 𝔭.fd.totA 𝔭.fd.totG 𝔣.L (SFT.Orientation.prodOp (𝔭.fd.resOp hA) 𝔭.fd.isoOp)),
      Pp hA P ∧ P.map (Orientation.glue n ox) = Orientation.sumRay (Reads.ofOrx hR 𝔭.smooth hsec (𝔭.S.or ha hF hsec)) (Orientation.unitOr 𝔭.fd.isIso_isoOp))
    -- (6) the sign of the necks
    (h6 : ∀ (hA : (dShift 𝔣.f 𝔣.Fch.r 𝔣.Fch.𝓜 (𝔭.z (pt1 𝔭.t))).IsFredholm) (P : PathNear 𝔭.fd.totA 𝔭.fd.totG 𝔣.L (SFT.Orientation.prodOp (𝔭.fd.resOp hA) 𝔭.fd.isoOp)), Pp hA P →
      ∀ (hW : (endSystem δ 𝔭.S.T.i.X.hB).pts ⊆ 𝔭.S.T.i.X.B.special ∪ range (𝔭.S.glCon 𝔭.C 𝔭.cyl T.i.X.keptF_subset T.i.X.lev_keptF 0).pt) {k₁ : ℕ} (𝒱 : DomainVar 𝔭.S.T.i.X.Srf.j (𝔭.S.T.i.X.B.special ∪ range (𝔭.S.glCon 𝔭.C 𝔭.cyl T.i.X.keptF_subset T.i.X.lev_keptF 0).pt) (EuclideanSpace ℝ (Fin k₁)))
        {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] (c : ConstraintCut ((𝔭.S.glCon 𝔭.C 𝔭.cyl T.i.X.keptF_subset T.i.X.lev_keptF 0).conV 𝔭.S.𝒜 𝔭.S.h 𝔭.S.D₀ (le_refl 2) 0 (EuclideanSpace ℝ (Fin k₁))) X₁)
        (c' : ConstraintCut (conFree (V' := NeckVars T.i.X.𝓕 (T.pt (𝔭.γ (pt1 𝔭.t))).1) 𝔭.S.𝒜 𝔭.S.h 𝔭.S.D₀ (le_refl 2) 0 (𝔭.S.glCon 𝔭.C 𝔭.cyl T.i.X.keptF_subset T.i.X.lev_keptF 0) (𝔭.S.glFree 𝔭.C T.i.X.cylF T.i.X.cylF_subset)) X₂),
        ∃ m, Pm m ∧ 𝔭.S.NeckInput (C := 𝔭.C) (hc := 𝔭.cyl) (j := 0) (hW := hW) (p := fun _ => False) 𝒱 c c' (CentreSetup.faceTan 𝔣.Fch 𝔣.hV 𝔭.hyT 𝔭.hyN 𝔭.fd 𝔭.fd_p) s₂ s₁ (floorS 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish 𝔠.top 𝔩.sq) (twoFloorsF 𝔣.𝒜 𝔠.map)
          (β := (ChartTriv.faceData 𝔣.Fch 𝔣.hV 𝔭.hyT 𝔭.smooth 𝔭.hyN).param.fibre.trans ((ChartTriv.faceData 𝔣.Fch 𝔣.hV 𝔭.hyT 𝔭.smooth 𝔭.hyN).param.codEq 𝔭.fd 𝔭.fd_q)) P 𝔭.fd.isIso_isoOp κK q₂ q₁ m)
    -- (7) the curves and the trivial cylinders of the floors
    {Au : PartKer 𝔩.D₀ 𝔩.𝒲 true (𝔩.b true) ≃L[ℝ] (XX bu × CC)} {Gu : PartForm 𝔣.𝒜 𝔠.map true ≃L[ℝ] (WW bu × DD)} {Av : PartKer 𝔩.D₀ 𝔩.𝒲 false (𝔩.b false) ≃L[ℝ] (XX bv × CC')} {Gv : PartForm 𝔣.𝒜 𝔠.map false ≃L[ℝ] (WW bv × DD')} {Cu : FredholmOp CC DD} {Cv : FredholmOp CC' DD'}
    (nu : Orientation.Near Au Gu s₂.op (Orientation.prodOp Tu Cu)) (nv : Orientation.Near Av Gv s₁.op (Orientation.prodOp Tv Cv)) (iu : Orientation.IsIso Cu) (iv : Orientation.IsIso Cv) {ku kv : ℕ}
    (h₂ : Orientation.glue nu (Orientation.levelOr s₂ Orientation.lineK (Orientation.constrOr _ B₂ (Orientation.sumK (vcx (partVar 𝔩.pt 𝔩.div true).rot_rot) (vcx (partRot_sq (T.i.X.floorPart.restr_ends 𝔠.ends true) (T.i.X.floorPart.choice 𝔩.D₀ true) fun x => ¬pF true x))) ((T.i.X.partCon 𝔣.𝒜 true).conOr ht₂) q₂)) = Orientation.sgn ku (Orientation.sumRay ou (Orientation.unitOr iu)))
    (h₁ : Orientation.glue nv (Orientation.levelOr s₁ Orientation.lineK (Orientation.constrOr _ B₁ (Orientation.sumK (vcx (partVar 𝔩.pt 𝔩.div false).rot_rot) (vcx (partRot_sq (T.i.X.floorPart.restr_ends 𝔠.ends false) (T.i.X.floorPart.choice 𝔩.D₀ false) fun x => ¬pF false x))) ((T.i.X.partCon 𝔣.𝒜 false).conOr ht₁) q₁)) = Orientation.sgn kv (Orientation.sumRay ov (Orientation.unitOr iv)))
    -- (8) the coordinates of the block data
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hcoord : BlockData.IsFloorCoord (X := XX) (W := WW) (C := CC × CC') (D := DD × DD') 𝔅 bu bv (Orientation.faceE (t.trans (floorS 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish 𝔠.top 𝔩.sq)) Au Av) (Orientation.faceF (k'.trans (twoFloorsF 𝔣.𝒜 𝔠.map)) Gu Gv) T₀.1 (Orientation.prodOp Cu Cv).1 ρ₀)
    -- (9) the words
    (hr : ∀ m, Pm m → (-1 : ℚ) ^ (m + (ku + kv)) = r) : BlockInputs 𝔅 bu bv T₀ Tu Tv ox ou ov r := by
  refine Exists.elim h2 fun n H => Exists.elim H fun hA H => Exists.elim H fun hR H => Exists.elim H fun P H => ?_
  refine Exists.elim (𝔭.cuts 0).2.2 fun k₁ K => Exists.elim K fun 𝒱 K => Exists.elim K fun X₁ K => Exists.elim K fun _ K => Exists.elim K fun _ K => Exists.elim K fun _ K => Exists.elim K fun c K => Exists.elim K fun X₂ K => Exists.elim K fun _ K => Exists.elim K fun _ K => Exists.elim K fun _ K => Nonempty.elim K fun c' => ?_
  refine Exists.elim (h6 hA P H.1 (𝔭.cuts 0).1 𝒱 c c') fun m L => ?_
  exact blockInputs_near_floors 𝔣.Fch 𝔣.hV 𝔭.hyT 𝔭.hyN 𝔭.fd 𝔭.fd_p 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish 𝔠.top 𝔩.sq hpF hs₂ hs₁ ζK 𝔭.fd_q hA 𝔩.compact 𝔠.level 𝔣.filled 𝔣.sub 𝔣.L_eq hB₂ hB₁ hRn (𝔭.cuts 0).2.1 hsec n hR P H.2 (𝔭.near 0) 𝔭.par_ne 𝔭.off 𝔭.def_zero ht₂ ht₁ hκ
    (CentreSetup.NearFaceCon.varInput_parts 𝔣.Fch 𝔣.hV 𝔭.hyT 𝔭.hyN 𝔭.fd 𝔭.fd_p 𝔭.isId 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish 𝔠.top 𝔩.sq 𝔩.par hpF hT0 hs₂ hs₁ ζK hζ₂ hζ₁ 𝔠.level hpos 𝔩.cls _ (𝔭.near 0) (fun _ => False) (fun _ h => h))
    L.2 nu nv iu iv h₂ h₁ hρ₀ hcoord (hr m L.1)

end SFT

/-! The statement is long. It is left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statement and the proof. -/
run_cmd
  for n in ["blockInputs"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
