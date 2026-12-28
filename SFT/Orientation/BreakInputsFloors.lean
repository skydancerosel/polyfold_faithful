import SFT.Orientation.BreakInputs
import SFT.Orientation.FaceChoices
import SFT.Orientation.VariationsFaceParts
import SFT.Orientation.FloorsNearFace

/-!
# The inputs of the sign rule for the two floors of a chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

`blockInputs_of_break` compares a building with two floors with a glued building `y` near it, for arbitrary coordinates of the two floors. Here the coordinates are those of a chart at the building with two floors.

* `FloorVarInput`: the input for variations, constraints and levels at `y`, in these coordinates.
* **`blockInputs_near_floors`**: `BlockInputs` with the operators of the two floors, with common constants at the interface. That the operator at the building is the sum of the two floors, and the inputs at `y` for the constraints and the variations, are proved. The following are hypotheses: the path of operators from the building to `y`; `FloorVarInput`; `CentreSetup.NeckInput`; the decomposition of the floors into curves and trivial cylinders with their orientations and coordinates; the sign of the words.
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

set_option maxHeartbeats 800000

section All

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x y : a.S.A.Obj} {hy : y ∈ a.S.A.X.PObj.smoothSet} {S : CentreSetup a 𝔉 bp hy}
  {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u} [Fintype (endSystem δ T.i.X.hB).Γ] [∀ i, Fintype (T.i.X.floorPart.sys i).Γ]
  {C₁ : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C₁} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C₁ Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V')
  (hyT : y ∈ T.V) (hyN : (T.pt y).1 ∈ Fch.N) {A : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (d : FillData A) (hp : d.p = (ChartTriv.faceData Fch hV hyT hy hyN).param.dr)
  {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y).1 (T.pt y).2)} {C : Perturbation.Change S.T.i.X T.i.X (T.pt y).2 Φ₀} (hI : S.IsIdOf hyT Φ₀)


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


/-- **Input (5) at `y`**, with the coordinates `floorS` at the centre and the coordinates of `y` as an object near the face. -/
def FloorVarInput (hW : (endSystem δ S.T.i.X.hB).pts ⊆ S.T.i.X.B.special ∪ range (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0).pt) : Prop :=
  S.VarInput (C := C) (hc := hc) (j := 0) (hW := hW) (p := fun _ => False) 𝒱 c c' (CentreSetup.faceTan Fch hV hyT hyN d hp) hpF hs s₂ s₁ pt D₀ (fun z => slope_ne_zero_of_orbit ho D₀ ⟨z.1, PEnd.pt_mem (.inr (.inr z))⟩) (fun _ h => h) (.refl ℝ _) (.refl ℝ _) (.refl ℝ _) (.refl ℝ _) ζK (floorS ho pt hs c₀ b₂ b₁ hD ht hNx) d.totA


variable (hq : d.q = (ChartTriv.faceData Fch hV hyT hy hyN).param.dq) (hA : A.IsFredholm) {L₀ : FredholmOp ((KSrc T.i.X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)}

variable {VV EB FB ZZ : Type} {𝒥 : Type} [Fintype 𝒥] {XX WW : 𝒥 → Type} [NormedAddCommGroup VV] [NormedSpace ℝ VV] [CompleteSpace VV] [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB] [NormedAddCommGroup FB] [NormedSpace ℝ FB] [CompleteSpace FB]
  [∀ b, NormedAddCommGroup (XX b)] [∀ b, NormedSpace ℝ (XX b)] [∀ b, CompleteSpace (XX b)] [∀ b, NormedAddCommGroup (WW b)] [∀ b, NormedSpace ℝ (WW b)] [∀ b, CompleteSpace (WW b)] [AddCommGroup ZZ] [Module ℝ ZZ] [TopologicalSpace ZZ] [T1Space ZZ]
  {bv bu : 𝒥} {𝔅 : BlockData VV EB FB (∀ b, XX b) (∀ b, WW b) ZZ} {T₀ : FredholmOp EB FB} {Tu : FredholmOp (XX bu) (WW bu)} {Tv : FredholmOp (XX bv) (WW bv)} {ox : Orientation.Or T₀} {ou : Orientation.Or Tu} {ov : Orientation.Or Tv} {r : ℚ}
  {CC DD CC' DD' : Type} [NormedAddCommGroup CC] [NormedSpace ℝ CC] [CompleteSpace CC] [NormedAddCommGroup DD] [NormedSpace ℝ DD] [CompleteSpace DD] [NormedAddCommGroup CC'] [NormedSpace ℝ CC'] [CompleteSpace CC'] [NormedAddCommGroup DD'] [NormedSpace ℝ DD'] [CompleteSpace DD']


include hs₂ hs₁ in
/-- **The inputs of the sign rule at a point `y` near the face, for the two floors of a chart.** The inputs (1), (3) and (4) are proved here. (2) is the path `P` with `hw`, (5) is `h5`, (6) is `h6`, (7) and (8) are `nu`, `nv`, `h₂`, `h₁`, `hcoord`, and (9) is `hr`. -/
theorem blockInputs_near_floors (hNc : IsCompactOperator Nx) (hl : ∀ m, T.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) {f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc T.i.X 𝒜 h) 0)} {s₀ : ℝ} (hf : IsFilledSection Fc T.i.D f W s₀) (hUW : 𝒰 ⊆ W) (hL₀ : L₀.1 = dShift f Fch.r Fch.𝓜 0)
    (hB₂ : B₂ = endVar 𝒜 (T.i.X.floorPart.restr_map h true) (T.i.X.floorPart.restr_ends ho true) (T.i.X.floorPart.choice D₀ true) (le_refl 2) 0 (pF true) (partVar pt hs true) (pts_part T.i.X.floorPart pts_subset_markedB true))
    (hB₁ : B₁ = endVar 𝒜 (T.i.X.floorPart.restr_map h false) (T.i.X.floorPart.restr_ends ho false) (T.i.X.floorPart.choice D₀ false) (le_refl 2) 0 (pF false) (partVar pt hs false) (pts_part T.i.X.floorPart pts_subset_markedB false))
    (hRn : ∀ i v, (floorExt 𝒜 (T.i.X.floorPart.restr_map h i) (T.i.X.floorPart.restr_ends ho i) (T.i.X.floorPart.choice D₀ i) (le_refl 2) 0 (pF i)).1 ((Tn i).symm v) = (Rn i).1 v)
    (hW' : (endSystem δ S.T.i.X.hB).pts ⊆ C.glIso.φ ⁻¹' {x | x.2 ∈ ((T.i.X.𝓕.T.F x.1).surf .exponential (T.i.X.𝓕.parO (T.pt y).1 x.1)).Z})
    {ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} (hsec : a.S.A.B.HasScPlusSectionsThrough)
    {t : EB ≃L[ℝ] (KSrc T.i.X 𝒜 h) 0} {k : FB ≃L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (n : Orientation.Near t k T₀ L₀)
    (hR : ChartTriv.FaceReads Fch hV hyT hy hyN hF hA d hp hq) (P : PathNear d.totA d.totG L₀ (SFT.Orientation.prodOp (d.resOp hA) d.isoOp))
    (hw : P.map (Orientation.glue n ox) = Orientation.sumRay (Reads.ofOrx hR hy hsec (S.or ha hF hsec)) (Orientation.unitOr d.isIso_isoOp))
    (hcon : S.NearFaceCon C hc 0) (hr0 : ∀ l, (T.pt y).1.1.1 l ≠ 0) (hu0 : ∀ x, Perturbation.Change.OffDiscs T.i.X x → x ∉ T.i.X.B.punct → uOf (T.pt y).1 x = uOf T.i.X.center x) (hp2 : (T.pt y).1.2 = 0)
    (ht₂ : (T.i.X.partCon 𝒜 true).IsTransversal (emC T.i.X.L) (fun y => T.i.X.B.a (T.i.X.floorPart.val true y)) fun y => T.i.X.B.u (T.i.X.floorPart.val true y)) (ht₁ : (T.i.X.partCon 𝒜 false).IsTransversal (emC T.i.X.L) (fun y => T.i.X.B.a (T.i.X.floorPart.val false y)) fun y => T.i.X.B.u (T.i.X.floorPart.val false y))
    {κK : Orientation.Or (Orientation.zK K)} (hκ : Orientation.conjOr ζK (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (Orientation.zK_equiv ζK) κK = vcx (rotK_sq (IfacePair T.i.X.B)))
    (h5 : FloorVarInput Fch hV hyT hyN d hp ho pt hs c₀ b₂ b₁ hD ht hNx hpF (s₂ := s₂) (s₁ := s₁) ζK (𝒱 := 𝒱) (c := c) (c' := c') hW)
    {q₂ : Orientation.Or (Rn true)} {q₁ : Orientation.Or (Rn false)} {m : ℕ}
    (h6 : S.NeckInput (C := C) (hc := hc) (j := 0) (hW := hW) (p := fun _ => False) 𝒱 c c' (CentreSetup.faceTan Fch hV hyT hyN d hp) s₂ s₁ (floorS ho pt hs c₀ b₂ b₁ hD ht hNx) (twoFloorsF 𝒜 h)
      (β := (ChartTriv.faceData Fch hV hyT hy hyN).param.fibre.trans ((ChartTriv.faceData Fch hV hyT hy hyN).param.codEq d hq)) P d.isIso_isoOp κK q₂ q₁ m)
    {Au : PartKer D₀ 𝒲 true b₂ ≃L[ℝ] (XX bu × CC)} {Gu : PartForm 𝒜 h true ≃L[ℝ] (WW bu × DD)} {Av : PartKer D₀ 𝒲 false b₁ ≃L[ℝ] (XX bv × CC')} {Gv : PartForm 𝒜 h false ≃L[ℝ] (WW bv × DD')} {Cu : FredholmOp CC DD} {Cv : FredholmOp CC' DD'}
    (nu : Orientation.Near Au Gu s₂.op (Orientation.prodOp Tu Cu)) (nv : Orientation.Near Av Gv s₁.op (Orientation.prodOp Tv Cv)) (iu : Orientation.IsIso Cu) (iv : Orientation.IsIso Cv) {ku kv : ℕ}
    (h₂ : Orientation.glue nu (Orientation.levelOr s₂ Orientation.lineK (Orientation.constrOr _ B₂ (Orientation.sumK (vcx (partVar pt hs true).rot_rot) (vcx (partRot_sq (T.i.X.floorPart.restr_ends ho true) (T.i.X.floorPart.choice D₀ true) fun x => ¬pF true x))) ((T.i.X.partCon 𝒜 true).conOr ht₂) q₂)) = Orientation.sgn ku (Orientation.sumRay ou (Orientation.unitOr iu)))
    (h₁ : Orientation.glue nv (Orientation.levelOr s₁ Orientation.lineK (Orientation.constrOr _ B₁ (Orientation.sumK (vcx (partVar pt hs false).rot_rot) (vcx (partRot_sq (T.i.X.floorPart.restr_ends ho false) (T.i.X.floorPart.choice D₀ false) fun x => ¬pF false x))) ((T.i.X.partCon 𝒜 false).conOr ht₁) q₁)) = Orientation.sgn kv (Orientation.sumRay ov (Orientation.unitOr iv)))
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hcoord : BlockData.IsFloorCoord (X := XX) (W := WW) (C := CC × CC') (D := DD × DD') 𝔅 bu bv (Orientation.faceE (t.trans (floorS ho pt hs c₀ b₂ b₁ hD ht hNx)) Au Av) (Orientation.faceF (k.trans (twoFloorsF 𝒜 h)) Gu Gv) T₀.1 (Orientation.prodOp Cu Cv).1 ρ₀)
    (hr : (-1 : ℚ) ^ (m + (ku + kv)) = r) : BlockInputs 𝔅 bu bv T₀ Tu Tv ox ou ov r :=
  blockInputs_of_break (S := S) (hc := hc) (hW := hW) hW' (p := fun _ => False) hpF hs _ _ _ _ pt D₀ (fun z => slope_ne_zero_of_orbit ho D₀ ⟨z.1, PEnd.pt_mem (.inr (.inr z))⟩) (fun _ h => h) (.refl ℝ _) (.refl ℝ _) (.refl ℝ _) (.refl ℝ _) ζK
    n (near_floorS ho pt hs c₀ b₂ b₁ hD ht hNx hNc hl hf Fch hUW hL₀ hB₂ hB₁ hRn hs₂ hs₁) (even_partVars pt hs false) (even_partCond (𝒜 := 𝒜) false) hsec hR P d.isIso_isoOp hw hcon 𝒜 hr0 hu0 hp2 h ht₂ ht₁ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hκ h5 h6 nu nv iu iv h₂ h₁ hρ₀ hcoord hr

end All

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proof. -/
run_cmd
  for n in ["FloorVarInput", "blockInputs_near_floors"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
