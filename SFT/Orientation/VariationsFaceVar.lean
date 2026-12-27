import SFT.Orientation.VariationsFaceDir
import SFT.Orientation.ChartFloors

/-!
# The components of the directions of the glued elements near a face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

`T` is a chart centred at a building with two floors, `y` an object near it, and `d` are the data of the filler at `y`. The parameters `e` of `T` are split into `-ṙ` and the elements of the two floors, and by `d.totA` into the tangent vectors at `y` and the part which the filler adds.

* `ChartData.eq_neg_paramE`, **`ChartData.twoParts_var`**: the component `ṙ` and the variation of the domain of `e` in this splitting.
* `CentreSetup.dtrG_totA_r`, `CentreSetup.dtrG_totA_v`: the direction at `y` which corresponds to the first part of `d.totA e` has the components `ṙ` and `v` of `e`.
* `CentreSetup.faceDir`: the direction `Dir x`. **`CentreSetup.faceDir_r`**: its component `ṙ` is `-κ (t₂ - t₁)`; **`CentreSetup.faceDir_levels`**: the four conditions for the levels; **`CentreSetup.faceDir_var`**: its variation of the domain is the sum of the variations of the two floors, which is the hypothesis `hv` of `CentreSetup.NearFaceCon.isFloorGluing`.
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
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}

attribute [local instance] fintypeFreeX

/-! ## 1. The splitting at the centre -/

namespace ChartData

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} [Fintype (endSystem δ X.hB).Γ] [∀ i, Fintype (X.floorPart.sys i).Γ] {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u}
  (ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u) (p : ∀ i, (X.floorPart.surf i).S)
  {𝒱 : DomainVar X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar} (hs : 𝒱.IsDivided X.floorPart)
  {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut ((X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar) X₁)
  {X₂ X₃ : Type} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [CompleteSpace X₃] (c₂ : ConstraintCut (partConV 𝒜 h D₀ 𝒱 true) X₂) (c₁ : ConstraintCut (partConV 𝒜 h D₀ 𝒱 false) X₃)
  [IsEmpty (FloorNode X.B)] (hD : CutVanishes D₀ X.condPts) (ht : X.B.top = 1)

omit [IsEmpty (FloorNode X.B)] in
/-- The coordinate `paramE` is `-ṙ`. -/
theorem eq_neg_paramE (r : Fin X.B.top → ℝ) (l : Fin X.B.top) : r l = -(X.paramE ht r) := by
  have h1 : ∀ l' : Fin X.B.top, l' = l := fun l' => Fin.ext (by have := l.2; have := l'.2; omega)
  exact ((neg_neg _).trans (congrArg r (h1 _))).symm

/-- **The variation of the domain** is the sum of the variations of the elements of the two floors. -/
theorem twoParts_var (q : (KSrc X 𝒜 h) 0) :
    q.2 = DomainVar.partE hs (boolE (fun i => 𝒱.partV X.floorPart i) ((c₂.incl ((twoPartsIso ho p hs c c₂ c₁ (bldIso c hD q).2).1 : X₂)).1, (c₁.incl ((twoPartsIso ho p hs c c₂ c₁ (bldIso c hD q).2).2 : X₃)).1)) := by
  have e1 := (cutPair_floors 𝒜 h ho D₀ (le_refl 2) 0 X.floorPart p 𝒱 (DomainVar.partE hs) (DomainVar.partE_val _) pts_subset_markedB (X.pointCon 𝒜) (ϖ := X.isUpper) X.mem_floorPart).incl_iso c c₂ c₁ (bldIso c hD q).2
  exact (congrArg Prod.fst (e1.trans (incl_bldIso c hD q))).symm

end ChartData

/-! ## 2. The directions at `y` -/

namespace CentreSetup

variable [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x y : a.S.A.Obj} {hy : y ∈ a.S.A.X.PObj.smoothSet} {S : CentreSetup a 𝔉 bp hy}
  {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u}
  {C₁ : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C₁} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C₁ Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V')
  (hyT : y ∈ T.V) (hyN : (T.pt y).1 ∈ Fch.N) {A : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (d : FillData A) (hp : d.p = (ChartTriv.faceData Fch hV hyT hy hyN).param.dr)

variable {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y).1 (T.pt y).2)} (C : Perturbation.Change S.T.i.X T.i.X (T.pt y).2 Φ₀) (hI : S.IsIdOf hyT Φ₀) (w : rangeS d.p)

include hp in
/-- The projection `d.p` is the derivative of the retraction. -/
theorem dp_eq : d.p = scDeriv (E := KSrc T.i.X 𝒜 h) (F := KSrc T.i.X 𝒜 h) (trU Fch.r) (trRetr Fch.r (kcen_mem_smooth (X := T.i.X) (𝒜 := 𝒜) (h := h)) kcen_add_mem) (ChartTriv.faceData Fch hV hyT hy hyN).z := hp

include hI in
/-- The direction at `y` which corresponds to the tangent part of `e` has the components `ṙ` of `e`. -/
theorem dtrG_totA_r (e : (KSrc T.i.X 𝒜 h) 0) : (S.dtrG C (S.Dgc (Reads.tanChange (p' := S.T.centrePt S.T.mem hy) (faceTan Fch hV hyT hyN d hp) S.M.tan (d.totA e).1))).1.1 = e.1.1 := by
  refine (dtrG_face_r Fch hV hyT hyN d hp C hI _).trans ?_
  rw [d.totA_fst, dp_eq Fch hV hyT hyN d hp]
  exact Fch.dr_r (ChartTriv.faceData Fch hV hyT hy hyN).param.cen_memU e

include hI in
/-- It has the variation of the domain of `e`. -/
theorem dtrG_totA_v (e : (KSrc T.i.X 𝒜 h) 0) : (S.dtrG C (S.Dgc (Reads.tanChange (p' := S.T.centrePt S.T.mem hy) (faceTan Fch hV hyT hyN d hp) S.M.tan (d.totA e).1))).2 = e.2 := by
  refine (dtrG_face_v Fch hV hyT hyN d hp C hI _).trans ?_
  rw [d.totA_fst, dp_eq Fch hV hyT hyN d hp]
  exact Fch.dr_v (ChartTriv.faceData Fch hV hyT hy hyN).param.cen_memU e

/-! ## 3. The direction `Dir x` -/

section Dir

attribute [local instance] ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

variable {E₂ E₁ K F₂ F₁ V₂ V₁ N₂ N₁ Y₂ Y₁ L₂ L₁ F L X₁ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [CompleteSpace V₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {B₂ : V₂ →L[ℝ] F₂} {B₁ : V₁ →L[ℝ] F₁} {e₂ : (V₂ × (E₂ × K)) →L[ℝ] N₂} {e₁ : (V₁ × (E₁ × K)) →L[ℝ] N₁} {c₂ : ConstraintCut e₂ Y₂} {c₁ : ConstraintCut e₁ Y₁}
  (s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂) (s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁) (s : (KSrc T.i.X 𝒜 h) 0 ≃L[ℝ] (ℝ × (L₂ × L₁))) (κ : ℝ)

/-- **The direction `Dir x`** at `y`: the element `(x₂, x₁)` of the two floors with the shifts `t₂`, `t₁` and the slices `y₂`, `y₁` gives the parameters `e = s⁻¹ (κ (t₂ - t₁), (y₂, y₁))` of the chart at the building, and `Dir x` corresponds to the tangent part of `e`. -/
abbrev faceDir : (Y₂ × Y₁) →ₗ[ℝ] S.Src 0 := dirMap s₂ s₁ s d.totA (Reads.tanChange (p' := S.T.centrePt S.T.mem hy) (faceTan Fch hV hyT hyN d hp) S.M.tan).toLinearMap κ

variable {s₂ s₁ s κ}

include hI in
/-- **The component `ṙ` of `Dir x`** is `-κ (t₂ - t₁)`, if the first coordinate of `s` is `-ṙ`. -/
theorem faceDir_r {l : Fin T.i.X.B.top} (hs₀ : ∀ e : (KSrc T.i.X 𝒜 h) 0, e.1.1 l = -(s e).1) (x : Y₂ × Y₁) : (S.dtrG C (S.Dgc (faceDir Fch hV hyT hyN d hp s₂ s₁ s κ x))).1.1 l = -(κ * ((s₂.toE x.1).1 - (s₁.toE x.2).1)) :=
  (congrFun (dtrG_totA_r Fch hV hyT hyN d hp C hI (s.symm (floorPar s₂ s₁ κ x))) l).trans ((hs₀ _).trans (by rw [s.apply_symm_apply, floorPar_apply]))

include hI in
/-- **The four conditions for the levels** in `NearFaceCon.levels_floorGlueFam`, for `κ > 0`. -/
theorem faceDir_levels {l : Fin T.i.X.B.top} (hs₀ : ∀ e : (KSrc T.i.X 𝒜 h) 0, e.1.1 l = -(s e).1) (hκ : 0 < κ) :
    (∀ z : L₂ × L₁, (S.dtrG C (S.Dgc (faceDir Fch hV hyT hyN d hp s₂ s₁ s κ (s₂.incl z.1, s₁.incl z.2)))).1.1 l = 0) ∧ (S.dtrG C (S.Dgc (faceDir Fch hV hyT hyN d hp s₂ s₁ s κ (s₂.shift 1, s₁.shift 1)))).1.1 l = 0 ∧
      (S.dtrG C (S.Dgc (faceDir Fch hV hyT hyN d hp s₂ s₁ s κ (s₂.shift 1, 0)))).1.1 l < 0 ∧ (S.dtrG C (S.Dgc (Reads.tanChange (p' := S.T.centrePt S.T.mem hy) (faceTan Fch hV hyT hyN d hp) S.M.tan (d.totA (s.symm (1, 0))).1))).1.1 l < 0 := by
  have key := faceDir_r Fch hV hyT hyN d hp C hI (s₂ := s₂) (s₁ := s₁) (s := s) (κ := κ) hs₀
  refine ⟨fun z => ?_, ?_, ?_, ?_⟩
  · rw [key, s₂.toE_incl, s₁.toE_incl, sub_self, mul_zero, neg_zero]
  · rw [key, s₂.toE_shift, s₁.toE_shift, sub_self, mul_zero, neg_zero]
  · rw [key, s₂.toE_shift, map_zero, Prod.fst_zero, sub_zero, mul_one]; exact neg_neg_of_pos hκ
  · rw [congrFun (dtrG_totA_r Fch hV hyT hyN d hp C hI (s.symm (1, 0))) l, hs₀, s.apply_symm_apply]; exact neg_neg_of_pos one_pos

variable [∀ i, Fintype (T.i.X.floorPart.sys i).Γ] {𝒲 : DomainVar T.i.X.Srf.j {x : T.i.X.Srf.S | x.2 ∈ (markedPieces T.i.X.B T.i.X.P x.1).Z} T.i.X.𝓕.DefPar} (hs : 𝒲.IsDivided T.i.X.floorPart)

include hI in
/-- **The variation of the domain of `Dir x`** is the sum of the variations `w₂ x₂`, `w₁ x₁` of the elements of the two floors. This is the hypothesis `hv` of `NearFaceCon.isFloorGluing`. The hypothesis `hs₁` is `ChartData.twoParts_var`. -/
theorem faceDir_var (w₂ : Y₂ →ₗ[ℝ] 𝒲.partV T.i.X.floorPart true) (w₁ : Y₁ →ₗ[ℝ] 𝒲.partV T.i.X.floorPart false) (h₂ : ∀ t, w₂ (s₂.shift t) = 0) (h₁ : ∀ t, w₁ (s₁.shift t) = 0)
    (hs₁ : ∀ e : (KSrc T.i.X 𝒜 h) 0, e.2 = DomainVar.partE hs (boolE (fun i => 𝒲.partV T.i.X.floorPart i) (w₂ (s₂.incl (s e).2.1), w₁ (s₁.incl (s e).2.2)))) (x : Y₂ × Y₁) :
    DomainVar.partE hs (boolE (fun i => 𝒲.partV T.i.X.floorPart i) (w₂ x.1, w₁ x.2)) = (S.dtrG C (S.Dgc (faceDir Fch hV hyT hyN d hp s₂ s₁ s κ x))).2 := by
  have e₂ : w₂ (s₂.incl (s₂.toE x.1).2) = w₂ x.1 := by
    conv_rhs => rw [← s₂.shift_add_incl x.1, map_add, h₂, zero_add]
  have e₁ : w₁ (s₁.incl (s₁.toE x.2).2) = w₁ x.2 := by
    conv_rhs => rw [← s₁.shift_add_incl x.2, map_add, h₁, zero_add]
  have e₃ : ∀ z : ℝ × (L₂ × L₁), z = floorPar s₂ s₁ κ x → DomainVar.partE hs (boolE (fun i => 𝒲.partV T.i.X.floorPart i) (w₂ (s₂.incl z.2.1), w₁ (s₁.incl z.2.2))) = DomainVar.partE hs (boolE (fun i => 𝒲.partV T.i.X.floorPart i) (w₂ x.1, w₁ x.2)) := by
    rintro _ rfl
    exact congrArg₂ (fun v₂ v₁ => DomainVar.partE hs (boolE (fun i => 𝒲.partV T.i.X.floorPart i) (v₂, v₁))) e₂ e₁
  exact ((dtrG_totA_v Fch hV hyT hyN d hp C hI (s.symm (floorPar s₂ s₁ κ x))).trans ((hs₁ _).trans (e₃ _ (s.apply_symm_apply _)))).symm

end Dir

end CentreSetup

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["twoParts_var", "dp_eq", "dtrG_totA_r", "dtrG_totA_v", "faceDir", "faceDir_r", "faceDir_levels", "faceDir_var"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
