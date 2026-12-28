import SFT.Orientation.FloorElements
import SFT.Orientation.VariationsFaceVar
import SFT.Orientation.VariationsFaceAssemble

/-!
# The constants and the variations of two floors at an object near a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3–18.4; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1.

Let `T` be a chart at a building with two floors and `y` a smooth object near it. An element `x` of the two floors gives a direction `Dir x` at `y` (`CentreSetup.faceDir`). Here the hypotheses of `CentreSetup.NearFaceCon.isFloorGluing` about the constants and the variations are derived from the data of the chart, for the coordinates `(-ṙ, (ξ₂, ξ₁)) ∘ (1 + N)` of the parameters.

* `ChartData.floorS`: these coordinates; `ChartData.floorS_r`, `ChartData.floorS_var`: their first coordinate and the variations of the domain.
* `ChartData.fst_incl_part`: the shift of a floor does not change the variation.
* `CentreSetup.exists_faceDir`: the parameters for `Dir x`.
* **`CentreSetup.floors_const_dir`**: the relations `hz`, `hf₂`, `hf₁` of `isFloorGluing` for `Dir x`.
* **`CentreSetup.floors_var_dir`**: the relation `hv`.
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

/-- A function which is `g` in the coordinates `T` and does not change under `1 + ν` is `g` in the coordinates `T ∘ (1 + ν)`. -/
theorem Orientation.eq_comp_unip {E L P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup L] [NormedSpace ℝ L] {ν : E →L[ℝ] E} (hν : ∀ x, ν (ν x) = 0) (T : E ≃L[ℝ] L) {f : E → P} {g : L → P} (h : ∀ e, f e = g (T e)) (h' : ∀ e, f (e + ν e) = f e) (e : E) : f e = g (((unip ν hν).trans T) e) :=
  (h' e).symm.trans (h _)

section All

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

/-! ## 1. The coordinates at the building -/

namespace ChartData

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} [Fintype (endSystem δ X.hB).Γ] [∀ i, Fintype (X.floorPart.sys i).Γ] {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u}
  (ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u) (pt : ∀ i, (X.floorPart.surf i).S)
  {𝒲 : DomainVar X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar} (hs : 𝒲.IsDivided X.floorPart)
  {X₀ : Type} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀] (c₀ : ConstraintCut ((X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar) X₀)
  {Y₂ Y₁ : Type} [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] (b₂ : ConstraintCut (partConV 𝒜 h D₀ 𝒲 true) Y₂) (b₁ : ConstraintCut (partConV 𝒜 h D₀ 𝒲 false) Y₁)
  [IsEmpty (FloorNode X.B)]

omit [IsEmpty (FloorNode X.B)] in
/-- **An element of a floor has the variation of its slice.** The shift of a floor does not change the variation. -/
theorem fst_incl_part (i : Bool) {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (b : ConstraintCut (partConV 𝒜 h D₀ 𝒲 i) Y) (x : Y) : (b.incl x).1 = (b.incl (((partSplit ho pt hs i b).toE x).2 : Y)).1 :=
  (congrArg Prod.fst (Orientation.incl_cutSplit b _ _ _ (floorOp_shift 𝒜 (X.floorPart.restr_map h i) (X.floorPart.restr_ends ho i) (X.floorPart.choice D₀ i) (le_refl 2) 0 _) (lev_floorShift 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 _) (conV_shift 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (X.partCon 𝒜 i)) x)).trans (zero_add _)

variable (hD : CutVanishes D₀ X.condPts) (ht : X.B.top = 1)

omit [IsEmpty (FloorNode X.B)] in
/-- The same for the splitting `oneSplit`. -/
theorem fst_incl_one (i : Bool) {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (b : ConstraintCut (partConV 𝒜 h D₀ 𝒲 i) Y) (x : Y) : (b.incl x).1 = (b.incl (((oneSplit ho pt hs ht i b).toE x).2 : Y)).1 := fst_incl_part ho pt hs i b x

variable {Nx : (KSrc X 𝒜 h) 0 →L[ℝ] (KSrc X 𝒜 h) 0} (hNx : ∀ q, Nx (Nx q) = 0) (hNp : ∀ q, (Nx q).1.1 = 0 ∧ (Nx q).2 = 0 ∧ SecSp.par (secO (Nx q)) = 0)

/-- The coordinates `(-ṙ, (ξ₂, ξ₁))` of the parameters, after the isomorphism `1 + N`. -/
abbrev floorS := (unip Nx hNx).trans (twoFloorsE ho pt hs c₀ b₂ b₁ hD ht)

omit [∀ i, Fintype (X.floorPart.sys i).Γ] [Fintype (endSystem δ X.hB).Γ] [IsEmpty (FloorNode X.B)] in
include hNp in
/-- `1 + N` does not change the gluing parameters and the variation of the domain. -/
theorem unip_components (e : (KSrc X 𝒜 h) 0) : (e + Nx e).1.1 = e.1.1 ∧ (e + Nx e).2 = e.2 :=
  ⟨(congrArg (e.1.1 + ·) (hNp e).1).trans (add_zero _), (congrArg (e.2 + ·) (hNp e).2.1).trans (add_zero _)⟩

omit [∀ i, Fintype (X.floorPart.sys i).Γ] [Fintype (endSystem δ X.hB).Γ] [IsEmpty (FloorNode X.B)] in
include hNp in
/-- `1 + N` does not change the asymptotic constants. -/
theorem secPar_unip (e : (KSrc X 𝒜 h) 0) : secPar (e + Nx e) = secPar e := (map_add _ _ _).trans ((congrArg (_ + ·) (hNp e).2.2).trans (add_zero _))

theorem floorS_apply (e : (KSrc X 𝒜 h) 0) : floorS ho pt hs c₀ b₂ b₁ hD ht hNx e = twoFloorsE ho pt hs c₀ b₂ b₁ hD ht (e + Nx e) := rfl

include hNp in
/-- The first coordinate is `-ṙ`. -/
theorem floorS_r (e : (KSrc X 𝒜 h) 0) (l : Fin X.B.top) : e.1.1 l = -(floorS ho pt hs c₀ b₂ b₁ hD ht hNx e).1 :=
  Orientation.eq_comp_unip hNx (twoFloorsE ho pt hs c₀ b₂ b₁ hD ht) (f := fun e => e.1.1 l) (g := fun q => -q.1) (fun e => X.eq_neg_paramE ht e.1.1 l) (fun e => congrFun (unip_components hNp e).1 l) e

include hNp in
/-- The variation of the domain is the sum of the variations of the two floors. -/
theorem floorS_var (e : (KSrc X 𝒜 h) 0) :
    e.2 = DomainVar.partE hs (boolE (fun i => 𝒲.partV X.floorPart i) ((b₂.incl ((floorS ho pt hs c₀ b₂ b₁ hD ht hNx e).2.1 : Y₂)).1, (b₁.incl ((floorS ho pt hs c₀ b₂ b₁ hD ht hNx e).2.2 : Y₁)).1)) :=
  Orientation.eq_comp_unip hNx (twoFloorsE ho pt hs c₀ b₂ b₁ hD ht) (f := fun e => e.2) (g := fun q => DomainVar.partE hs (boolE (fun i => 𝒲.partV X.floorPart i) ((b₂.incl (q.2.1 : Y₂)).1, (b₁.incl (q.2.2 : Y₁)).1))) (fun e => twoParts_var ho pt hs c₀ b₂ b₁ hD e) (fun e => (unip_components hNp e).2) e

end ChartData

/-! ## 2. The relations at `y` -/

namespace CentreSetup

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x y : a.S.A.Obj} {hy : y ∈ a.S.A.X.PObj.smoothSet} {S : CentreSetup a 𝔉 bp hy}
  {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u} [Fintype (endSystem δ T.i.X.hB).Γ] [∀ i, Fintype (T.i.X.floorPart.sys i).Γ]
  {C₁ : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C₁} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C₁ Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V')
  (hyT : y ∈ T.V) (hyN : (T.pt y).1 ∈ Fch.N) {A : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (d : FillData A) (hp : d.p = (ChartTriv.faceData Fch hV hyT hy hyN).param.dr)
  {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y).1 (T.pt y).2)} {C : Perturbation.Change S.T.i.X T.i.X (T.pt y).2 Φ₀} (hI : S.IsIdOf hyT Φ₀)

section Dir

variable {E₂ E₁ K F₂ F₁ V₂ V₁ N₂ N₁ Y₂ Y₁ L₂ L₁ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [CompleteSpace V₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
  {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {B₂ : V₂ →L[ℝ] F₂} {B₁ : V₁ →L[ℝ] F₁} {e₂ : (V₂ × (E₂ × K)) →L[ℝ] N₂} {e₁ : (V₁ × (E₁ × K)) →L[ℝ] N₁} {c₂ : ConstraintCut e₂ Y₂} {c₁ : ConstraintCut e₁ Y₁}

/-- **The parameters for the direction `Dir x`**: `Dir x` corresponds to the tangent part of the vector `e` with the coordinates `(κ (t₂ - t₁), (y₂, y₁))`. -/
theorem exists_faceDir (s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂) (s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁) (s : (KSrc T.i.X 𝒜 h) 0 ≃L[ℝ] (ℝ × (L₂ × L₁))) (κ : ℝ) (x : Y₂ × Y₁) :
    ∃ e, faceDir Fch hV hyT hyN d hp s₂ s₁ s κ x = Reads.tanChange (p' := S.T.centrePt S.T.mem hy) (faceTan Fch hV hyT hyN d hp) S.M.tan (d.totA e).1 ∧ s e = (κ * ((s₂.toE x.1).1 - (s₁.toE x.2).1), ((s₂.toE x.1).2, (s₁.toE x.2).2)) :=
  ⟨_, rfl, s.apply_symm_apply _⟩

include hI in
/-- **The variation of the domain of `Dir x`**, if the variation of `e` is the sum of functions `g₂`, `g₁` of the slices of the two floors. -/
theorem faceDir_var_slice {𝒲 : DomainVar T.i.X.Srf.j {x : T.i.X.Srf.S | x.2 ∈ (markedPieces T.i.X.B T.i.X.P x.1).Z} T.i.X.𝓕.DefPar} (hs : 𝒲.IsDivided T.i.X.floorPart) (s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂) (s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁) (s : (KSrc T.i.X 𝒜 h) 0 ≃L[ℝ] (ℝ × (L₂ × L₁))) (κ : ℝ)
    (g₂ : L₂ → 𝒲.partV T.i.X.floorPart true) (g₁ : L₁ → 𝒲.partV T.i.X.floorPart false) (hg : ∀ e : (KSrc T.i.X 𝒜 h) 0, e.2 = DomainVar.partE hs (boolE (fun i => 𝒲.partV T.i.X.floorPart i) (g₂ (s e).2.1, g₁ (s e).2.2))) (x : Y₂ × Y₁) :
    DomainVar.partE hs (boolE (fun i => 𝒲.partV T.i.X.floorPart i) (g₂ (s₂.toE x.1).2, g₁ (s₁.toE x.2).2)) = (S.dtrG C (S.Dgc (faceDir Fch hV hyT hyN d hp s₂ s₁ s κ x))).2 :=
  (exists_faceDir (S := S) Fch hV hyT hyN d hp s₂ s₁ s κ x).elim fun e h0 =>
    (((congrArg (fun v => (S.dtrG C (S.Dgc v)).2) h0.1).trans (dtrG_totA_v Fch hV hyT hyN d hp C hI e)).trans ((hg e).trans (congrArg (fun q : ℝ × (L₂ × L₁) => DomainVar.partE hs (boolE (fun i => 𝒲.partV T.i.X.floorPart i) (g₂ q.2.1, g₁ q.2.2))) h0.2))).symm

end Dir

set_option maxHeartbeats 1600000

-- the two floors at the building
variable {D₀ : PunctChoice (endSystem δ T.i.X.hB) J T.i.X.B.a T.i.X.B.u} (ho : HasOrbitEnds (endSystem δ T.i.X.hB) J T.i.X.B.a T.i.X.B.u) (pt : ∀ i, (T.i.X.floorPart.surf i).S)
  {𝒲 : DomainVar T.i.X.Srf.j {x : T.i.X.Srf.S | x.2 ∈ (markedPieces T.i.X.B T.i.X.P x.1).Z} T.i.X.𝓕.DefPar} (hs : 𝒲.IsDivided T.i.X.floorPart)
  {X₀ : Type} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀] (c₀ : ConstraintCut ((T.i.X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 T.i.X.𝓕.DefPar) X₀)
  {Y₂ Y₁ : Type} [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] (b₂ : ConstraintCut (partConV 𝒜 h D₀ 𝒲 true) Y₂) (b₁ : ConstraintCut (partConV 𝒜 h D₀ 𝒲 false) Y₁)
  [IsEmpty (FloorNode T.i.X.B)] (hD : CutVanishes D₀ T.i.X.condPts) (ht : T.i.X.B.top = 1)
  {Nx : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] (KSrc T.i.X 𝒜 h) 0} (hNx : ∀ q, Nx (Nx q) = 0) (hNp : ∀ q, (Nx q).1.1 = 0 ∧ (Nx q).2 = 0 ∧ SecSp.par (secO (Nx q)) = 0)
  {pF : ∀ i, (T.i.X.floorPart.sys i).Γ → Prop} [∀ i, DecidablePred (pF i)] (hpF : ∀ i (y : (T.i.X.floorPart.sys i).Γ), pF i y ↔ T.i.X.floorPart.val i y.1 ∉ T.i.X.B.neg ∪ T.i.X.B.pos)
-- the same floors in the variables: variation, constants at the free ends, section, constants at the interface
variable {E₂ E₁ K F₂ F₁ N₂ N₁ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁]
  {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {B₂ : (𝒲.partV T.i.X.floorPart true × ({y // ¬pF true y} → ℝ × ℝ)) →L[ℝ] F₂} {B₁ : (𝒲.partV T.i.X.floorPart false × ({y // ¬pF false y} → ℝ × ℝ)) →L[ℝ] F₁}
  {e₂ : ((𝒲.partV T.i.X.floorPart true × ({y // ¬pF true y} → ℝ × ℝ)) × (E₂ × K)) →L[ℝ] N₂} {e₁ : ((𝒲.partV T.i.X.floorPart false × ({y // ¬pF false y} → ℝ × ℝ)) × (E₁ × K)) →L[ℝ] N₁} {c₂ : ConstraintCut e₂ Y₂} {c₁ : ConstraintCut e₁ Y₁}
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

include hI hNp hs₂ hs₁ hc₂ hc₁ hζ₂ hζ₁ in
/-- **The constants of the two floors and the direction `Dir x`**: the relations `hz`, `hf₂`, `hf₁` of `NearFaceCon.isFloorGluing`, with the shift of the lowest floor as the level. -/
theorem floors_const_dir (hB : ∀ m, T.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hr : ∀ l, (T.pt y).1.1.1 l ≠ 0) (hκ : ∀ l, κ * deriv Neck.expProfile ((T.pt y).1.1.1 l) = -1) (x : Y₂ × Y₁) {t : T.i.X.Sp 0}
    (hx : t = S.dtrG C (S.Dgc (faceDir Fch hV hyT hyN d hp s₂ s₁ (floorS ho pt hs c₀ b₂ b₁ hD ht hNx) κ x))) :
    (∀ z, ζK ((c₂.incl x.1).2.2 - (c₁.incl x.2).2.2) z = (deriv Neck.expProfile ((T.pt y).1.1.1 (ifaceIdx T.i.X.hB z)) * t.1.1 (ifaceIdx T.i.X.hB z) + ((ifPar T.i.X.hB z t.1.2.2).2.1 - (ifPar T.i.X.hB z t.1.2.2).1), perOf T.i.X.B z.1.1 * (ifPar T.i.X.hB z t.1.2.2).2.2.2)) ∧
      (∀ z, (c₂.incl x.1).1.2 z = freeCst hpF 0 (T.pt y).1 t true z + ((s₁.toE x.2).1, 0)) ∧ ∀ z, (c₁.incl x.2).1.2 z = freeCst hpF 0 (T.pt y).1 t false z + ((s₁.toE x.2).1, 0) := by
  refine (exists_faceDir (S := S) Fch hV hyT hyN d hp s₂ s₁ (floorS ho pt hs c₀ b₂ b₁ hD ht hNx) κ x).elim fun e h0 => ?_
  exact floors_const_centre (X := T.i.X) (𝒜 := 𝒜) (h := h) ho pt hs c₀ b₂ b₁ hpF θ ζK C₁ ht hB hD hζ₂ hζ₁ hr ((dtrG_face_read Fch hV hyT hyN d hp C hI e (hx.trans (congrArg (fun v => S.dtrG C (S.Dgc v)) h0.1))).1.trans (unip_components (X := T.i.X) (𝒜 := 𝒜) (h := h) hNp e).1.symm)
    ((dtrG_face_read Fch hV hyT hyN d hp C hI e (hx.trans (congrArg (fun v => S.dtrG C (S.Dgc v)) h0.1))).2.2.trans (congrArg endRead (secPar_unip (X := T.i.X) (𝒜 := 𝒜) (h := h) hNp e).symm)) hκ (hs₂ x.1).symm (hs₁ x.2).symm ((floorS_apply ho pt hs c₀ b₂ b₁ hD ht hNx e).symm.trans h0.2) (hc₂ x.1) (hc₁ x.2)

include hI hNp hs₂ hs₁ hv₂ hv₁ in
/-- **The variations of the two floors and the direction `Dir x`**: the relation `hv` of `NearFaceCon.isFloorGluing`. -/
theorem floors_var_dir (x : Y₂ × Y₁) : DomainVar.partE hs (boolE (fun i => 𝒲.partV T.i.X.floorPart i) ((c₂.incl x.1).1.1, (c₁.incl x.2).1.1)) =
    (S.dtrG C (S.Dgc (faceDir Fch hV hyT hyN d hp s₂ s₁ (floorS ho pt hs c₀ b₂ b₁ hD ht hNx) κ x))).2 := by
  have k₂ : (c₂.incl x.1).1.1 = (b₂.incl ((s₂.toE x.1).2 : Y₂)).1 := (hv₂ x.1).trans ((fst_incl_one (X := T.i.X) (𝒜 := 𝒜) (h := h) ho pt hs ht true b₂ x.1).trans (congrArg (fun q => (b₂.incl (q.2 : Y₂)).1) (hs₂ x.1).symm))
  have k₁ : (c₁.incl x.2).1.1 = (b₁.incl ((s₁.toE x.2).2 : Y₁)).1 := (hv₁ x.2).trans ((fst_incl_one (X := T.i.X) (𝒜 := 𝒜) (h := h) ho pt hs ht false b₁ x.2).trans (congrArg (fun q => (b₁.incl (q.2 : Y₁)).1) (hs₁ x.2).symm))
  exact (congrArg₂ (fun v₂ v₁ => DomainVar.partE hs (boolE (fun i => 𝒲.partV T.i.X.floorPart i) (v₂, v₁))) k₂ k₁).trans
    (faceDir_var_slice (S := S) Fch hV hyT hyN d hp hI hs s₂ s₁ (floorS ho pt hs c₀ b₂ b₁ hD ht hNx) κ (fun y => (b₂.incl (y : Y₂)).1) (fun y => (b₁.incl (y : Y₁)).1) (floorS_var ho pt hs c₀ b₂ b₁ hD ht hNx hNp) x)

end CentreSetup

end All

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["floorS", "floorS_apply", "floorS_r", "floorS_var", "fst_incl_part", "fst_incl_one", "exists_faceDir", "faceDir_var_slice", "floors_const_dir", "floors_var_dir"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
