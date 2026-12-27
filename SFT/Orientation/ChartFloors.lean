import SFT.Orientation.UnionDomain
import SFT.Orientation.DividedVariations
import SFT.Orientation.BuildingSplit
import SFT.Orientation.BreakPoints

/-!
# The linearization at a building as the sum of the operators of its floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), Proposition 1.7.1 and §1.8.

Let `X` be a chart centred at a building without nodes and with at least two floors. The surface is divided into the lowest floor and the union of the other floors.

* `ChartData.floorPart`: the two parts of the building.
* `ChartData.near_bldVar`: the forms of the variations can be replaced by others with the same parameters; by `DomainVar.exists_divided` there are such forms which can be cut off to the two parts.
* **`ChartData.near_floorPart`**: the derivative of the section at the centre is, up to a compact operator, the direct sum of `0` on the gluing parameters `ℝ^N`, the operator of the upper floors and the operator of the lowest floor. `ChartData.near_twoFloors`: for two floors the gluing parameter and the two shifts are real numbers.
* `ChartData.even_partV`, `ChartData.even_partN`: the spaces of the variations and of the values of the constraints of a part have even dimension.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

/-! ## 0. Operators with parameters -/

namespace Orientation

section Param

variable {K K' Y Z Z' F F' : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [NormedAddCommGroup K'] [NormedSpace ℝ K'] [FiniteDimensional ℝ K'] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [CompleteSpace Z']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] {S : FredholmOp Y F} {T : FredholmOp Z F} {T' : FredholmOp Z' F'}

/-- An operator `0 ⊕ T` with parameters `K`, in other coordinates of `T`. -/
theorem near_param_trans {b : Y ≃L[ℝ] (K × Z)} (hb : Near b (punitE F) S (prodOp (zK K) T)) {a : Z ≃L[ℝ] Z'} {g : F ≃L[ℝ] F'} (h : Near a g T T') :
    Near (b.trans ((ContinuousLinearEquiv.refl ℝ K).prodCongr a)) ((punitE F).trans ((ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr g)) S (prodOp (zK K) T') :=
  hb.trans ((near_id (zK K)).sum h)

/-- A change of the operator by a compact one before a change of the coordinates. -/
theorem near_refl_trans {T₀ : FredholmOp Z F} (h₀ : Near (ContinuousLinearEquiv.refl ℝ Z) (ContinuousLinearEquiv.refl ℝ F) T₀ T) {a : Z ≃L[ℝ] Z'} {g : F ≃L[ℝ] F'} (h : Near a g T T') : Near a g T₀ T' := h₀.trans h

/-- **Two floors with one parameter**: other coordinates of the parameter and of the levels of the two floors. -/
theorem near_two_reindex {X₂ X₁ G₂ G₁ L₂ L₁ W₂ W₁ W₂' W₁' : Type*} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [CompleteSpace G₂] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [CompleteSpace G₁]
    [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [FiniteDimensional ℝ W₂] [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁]
    [NormedAddCommGroup W₂'] [NormedSpace ℝ W₂'] [FiniteDimensional ℝ W₂'] [NormedAddCommGroup W₁'] [NormedSpace ℝ W₁'] [FiniteDimensional ℝ W₁'] {T₂ : FredholmOp X₂ G₂} {T₁ : FredholmOp X₁ G₁} {d₂ : ShiftSplit T₂ W₂ L₂} {d₁ : ShiftSplit T₁ W₁ L₁}
    {b : Y ≃L[ℝ] (K × (L₂ × L₁))} {g : F ≃L[ℝ] (PUnit.{1} × (G₂ × G₁))} (hb : Near b g S (prodOp (zK K) (prodOp d₂.op d₁.op))) (e : K ≃L[ℝ] K') (e₂ : W₂ ≃L[ℝ] W₂') (e₁ : W₁ ≃L[ℝ] W₁') :
    Near (b.trans (e.prodCongr (ContinuousLinearEquiv.refl ℝ (L₂ × L₁)))) (g.trans ((ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (ContinuousLinearEquiv.refl ℝ (G₂ × G₁)))) S (prodOp (zK K') (prodOp (d₂.reindex e₂).op (d₁.reindex e₁).op)) := by
  rw [ShiftSplit.reindex_op_eq, ShiftSplit.reindex_op_eq]
  exact hb.trans ((near_of_eq (zK_equiv e)).sum (near_id _))

end Param

end Orientation

/-! ## 1. The parts of the building -/

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

namespace ChartData

variable (X : ChartData δ)

/-- `true` for the floors above the lowest one. -/
def isUpper (k : Fin (X.B.top + 1)) : Bool := decide (0 < k.1)

/-- **The two parts of the building**: `false` is the lowest floor, `true` the union of the other floors. -/
def floorPart : (endSystem δ X.hB).Partition Bool where
  U i := ⟨{x | X.isUpper (flo X.hB x) = i}, (X.hB.isClopen_floor fun m => decide (0 < m) = i).2⟩
  closed i := (X.hB.isClopen_floor fun m => decide (0 < m) = i).1
  sat i x y hxy hx := (congrArg X.isUpper (X.floorLev.pair x y hxy)).symm.trans hx
  cover x := ⟨X.isUpper (flo X.hB x), rfl, fun _ h => h.symm⟩

theorem mem_floorPart (x : X.Srf.S) (i : Bool) : x ∈ X.floorPart.U i ↔ X.isUpper (X.floorLev.fl x) = i := Iff.rfl

/-- Both parts have points. -/
theorem nonempty_floorPart (ht : 0 < X.B.top) (i : Bool) : Nonempty (X.floorPart.surf i).S := by
  obtain ⟨k, hk⟩ : ∃ k : Fin (X.B.top + 1), X.isUpper k = i := by
    cases i
    · exact ⟨0, rfl⟩
    · exact ⟨Fin.last _, decide_eq_true ht⟩
  obtain ⟨x, hx⟩ := X.A.nonempty k
  have h1 : x ∈ X.floorPart.U i := (X.mem_floorPart x i).2 ((congrArg X.isUpper (X.floorLev.floor k x hx)).trans hk)
  exact ⟨(exists_pval (hU := X.floorPart.closed i) h1).choose⟩

variable {X} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} [Fintype (endSystem δ X.hB).Γ] [∀ i, Fintype (X.floorPart.sys i).Γ] {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u}
  (ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u) (p : ∀ i, (X.floorPart.surf i).S)
  {𝒱 : DomainVar X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar} (hs : 𝒱.IsDivided X.floorPart)

/-- The variations of the domain of a part. -/
def partVar (i : Bool) : DomainVar (X.floorPart.surf i).j (X.floorPart.val i ⁻¹' {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z}) (𝒱.partV X.floorPart i) :=
  DomainVar.restr X.floorPart p 𝒱 (DomainVar.partE hs) (DomainVar.partE_val _) i

variable (X 𝒜) in
/-- The constraints of a part. -/
def partCon (i : Bool) := (X.pointCon 𝒜).restr (𝒰 := X.floorPart) (ϖ := X.isUpper) X.mem_floorPart i

variable (𝒜 h D₀ 𝒱) in
/-- The constraints of a part on the variations, the constants and the sections. -/
abbrev partConV (i : Bool) := (X.partCon 𝒜 i).conV 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (𝒱.partV X.floorPart i)

/-- **The operator of a part** with variations and constraints, and the shifts of its floors. -/
def partSplit (i : Bool) {X' : Type} [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] (c' : ConstraintCut (partConV 𝒜 h D₀ 𝒱 i) X') :=
  floorSplit 𝒜 (X.floorPart.restr_map h i) (X.floorPart.restr_ends ho i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (partVar p hs i) (X.partCon 𝒜 i) (pts_part X.floorPart pts_subset_markedB i) c'

variable {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut ((X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar) X₁)
  {X₂ X₃ : Type} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [CompleteSpace X₃] (c₂ : ConstraintCut (partConV 𝒜 h D₀ 𝒱 true) X₂) (c₁ : ConstraintCut (partConV 𝒜 h D₀ 𝒱 false) X₃)

/-- **The variables of the building are those of its two parts.** -/
def twoPartsIso : CutPair.Ker c (X.floorLev.lev 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2)) ≃L[ℝ] (CutPair.Ker c₂ ((X.floorLev.restr (𝒰 := X.floorPart) (ϖ := X.isUpper) X.mem_floorPart true).lev 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h true)) ((X.floorPart.choice D₀ true).fields 𝒜 (X.floorPart.restr_map h true)) (le_refl 2)) ×
    CutPair.Ker c₁ ((X.floorLev.restr (𝒰 := X.floorPart) (ϖ := X.isUpper) X.mem_floorPart false).lev 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h false)) ((X.floorPart.choice D₀ false).fields 𝒜 (X.floorPart.restr_map h false)) (le_refl 2))) :=
  (cutPair_floors 𝒜 h ho D₀ (le_refl 2) 0 X.floorPart p 𝒱 (DomainVar.partE hs) (DomainVar.partE_val _) pts_subset_markedB (X.pointCon 𝒜) (ϖ := X.isUpper) X.mem_floorPart).iso c c₂ c₁

/-- The forms of the building are those of its two parts. -/
def twoPartsForm : ((mapBundle 𝒜 h).sp 2 (le_refl 2)) 0 ≃L[ℝ] (((mapBundle 𝒜 (X.floorPart.restr_map h true)).sp 2 (le_refl 2)) 0 × ((mapBundle 𝒜 (X.floorPart.restr_map h false)).sp 2 (le_refl 2)) 0) :=
  ((isSplit_map 𝒜 h X.floorPart).formU (le_refl 2) 0).symm

/-- **The operator of the floors** with the given variations is the direct sum of the operators of the two parts. -/
theorem near_parts : Orientation.Near (twoPartsIso ho p hs c c₂ c₁) (twoPartsForm (𝒜 := 𝒜) (h := h)) (floorSplit 𝒜 h ho D₀ (le_refl 2) 0 𝒱 (X.pointCon 𝒜) pts_subset_markedB c).op (Orientation.prodOp (partSplit ho p hs true c₂).op (partSplit ho p hs false c₁).op) :=
  near_floors 𝒜 h ho D₀ (le_refl 2) 0 X.floorPart p 𝒱 (DomainVar.partE hs) (DomainVar.partE_val _) pts_subset_markedB (X.pointCon 𝒜) (ϖ := X.isUpper) X.mem_floorPart c c₂ c₁

variable [IsEmpty (FloorNode X.B)] {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ}

/-- The operator of the floors does not depend on the forms of the variations, up to a compact operator. -/
theorem near_bldVar : Orientation.Near (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) (bldOp c ho) (floorSplit 𝒜 h ho D₀ (le_refl 2) 0 𝒱 (X.pointCon 𝒜) pts_subset_markedB c).op :=
  near_slice (cpt_columns c _ _ _) _ _ fun _ => rfl

/-- **The derivative of the section at a building** is, up to a compact operator, the direct sum of `0` on the gluing parameters, the operator of the upper floors and the operator of the lowest floor. -/
theorem near_floorPart (hf : IsReadSection Fc D f W s₂) (hv : ZSp.rest X.v₀ ∈ ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).smooth) (hD : CutVanishes D₀ X.condPts) {S : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 (le_refl 2)) 0)}
    (hS : S.1 = scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W} ∩ kquad X 𝒜 h) (fun v => f (kcen X 𝒜 h + v) - f (kcen X 𝒜 h)) 0) :
    Orientation.Near ((bldIso c hD).trans ((ContinuousLinearEquiv.refl ℝ (Fin X.B.top → ℝ)).prodCongr (twoPartsIso ho p hs c c₂ c₁)))
      ((punitE (((mapBundle 𝒜 h).sp 2 (le_refl 2)) 0)).trans ((ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (twoPartsForm (𝒜 := 𝒜) (h := h)))) S
      (Orientation.prodOp (Orientation.zK (Fin X.B.top → ℝ)) (Orientation.prodOp (partSplit ho p hs true c₂).op (partSplit ho p hs false c₁).op)) :=
  near_param_trans (near_bldIso c ho hf hv hD hS) (near_refl_trans (near_bldVar (𝒱 := 𝒱) ho c) (near_parts ho p hs c c₂ c₁))

/-! ## 2. Two floors -/

variable (X) in
/-- With two floors each part is one floor. -/
@[reducible] def uniqueUpper (ht : X.B.top = 1) (i : Bool) : Unique {k // X.isUpper k = i} where
  default := ⟨⟨i.toNat, by have := i.toNat_le; omega⟩, by cases i <;> rfl⟩
  uniq k := by
    obtain ⟨⟨k, hk⟩, h⟩ := k
    refine Subtype.ext (Fin.ext ?_)
    change k = i.toNat
    have h' : decide (0 < k) = i := h
    cases i
    · have := of_decide_eq_false h'; change k = 0; omega
    · have := of_decide_eq_true h'; change k = 1; omega

variable (X) in
/-- The level of the one floor of a part as a real number. -/
def partLevE (ht : X.B.top = 1) (i : Bool) : ({k // X.isUpper k = i} → ℝ) ≃L[ℝ] ℝ :=
  letI := X.uniqueUpper ht i
  ContinuousLinearEquiv.funUnique {k // X.isUpper k = i} ℝ ℝ

variable (X) in
/-- The one gluing parameter as a real number `-r`: this is the coordinate which grows in the outward direction, away from the quadrant `r ≥ 0`. -/
def paramE (ht : X.B.top = 1) : (Fin X.B.top → ℝ) ≃L[ℝ] ℝ :=
  letI : Unique (Fin X.B.top) := ⟨⟨⟨0, by omega⟩⟩, fun k => Fin.ext (by have := k.2; change k.1 = 0; omega)⟩
  (ContinuousLinearEquiv.funUnique (Fin X.B.top) ℝ ℝ).trans (ContinuousLinearEquiv.neg ℝ)

/-- The operator of one of the two floors, with the shift as a real number. -/
def oneSplit (ht : X.B.top = 1) (i : Bool) {X' : Type} [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] (c' : ConstraintCut (partConV 𝒜 h D₀ 𝒱 i) X') :=
  (partSplit ho p hs i c').reindex (X.partLevE ht i)

/-- **Two floors**: the derivative of the section at the building is, up to a compact operator, the direct sum of `0` on the gluing parameter in `ℝ`, the operator of the upper floor and the operator of the lower floor. -/
theorem near_twoFloors (ht : X.B.top = 1) (hf : IsReadSection Fc D f W s₂) (hv : ZSp.rest X.v₀ ∈ ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).smooth) (hD : CutVanishes D₀ X.condPts) {S : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 (le_refl 2)) 0)}
    (hS : S.1 = scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W} ∩ kquad X 𝒜 h) (fun v => f (kcen X 𝒜 h + v) - f (kcen X 𝒜 h)) 0) :
    Orientation.Near (((bldIso c hD).trans ((ContinuousLinearEquiv.refl ℝ (Fin X.B.top → ℝ)).prodCongr (twoPartsIso ho p hs c c₂ c₁))).trans ((X.paramE ht).prodCongr (ContinuousLinearEquiv.refl ℝ _)))
      (((punitE (((mapBundle 𝒜 h).sp 2 (le_refl 2)) 0)).trans ((ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (twoPartsForm (𝒜 := 𝒜) (h := h)))).trans ((ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (ContinuousLinearEquiv.refl ℝ _))) S
      (Orientation.prodOp (Orientation.zK ℝ) (Orientation.prodOp (oneSplit ho p hs ht true c₂).op (oneSplit ho p hs ht false c₁).op)) :=
  near_two_reindex (near_floorPart ho p hs c c₂ c₁ hf hv hD hS) (X.paramE ht) (X.partLevE ht true) (X.partLevE ht false)

/-! ## 3. Even dimensions -/

omit [IsEmpty (FloorNode X.B)] in
include p hs in
/-- **The space of the variations of a part has even dimension**: it is isomorphic to a complex vector space `H¹`. -/
theorem even_partV (i : Bool) : Even (finrank ℝ (𝒱.partV X.floorPart i)) := (partVar p hs i).even_finrank

variable (X 𝒜) in
/-- **The values of the constraints of a part have even dimension**: there are two conditions for each additional point. -/
theorem even_partN (i : Bool) : Even (finrank ℝ (∀ q : {q : X.K.pts // X.isUpper (X.floorLev.fl ((X.pointCon 𝒜).pt q)) = i}, RN (X.K.type (q.1 : X.Srf.S)).d × (Fin (levN X (q.1 : X.Srf.S)) → ℝ))) := by
  classical
  have h1 : ∀ z : X.K.pts, finrank ℝ (RN (X.K.type (z : X.Srf.S)).d × (Fin (levN X (z : X.Srf.S)) → ℝ)) = 2 := fun z => by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_fin_fun, (X.K.type z).codim, levN]
    split_ifs <;> rfl
  have := Fintype.ofFinite {q : X.K.pts // X.isUpper (X.floorLev.fl ((X.pointCon 𝒜).pt q)) = i}
  rw [finrank_pi_fintype, Finset.sum_congr rfl fun q _ => h1 q.1, Finset.sum_const, smul_eq_mul]
  exact even_two.mul_left _

end ChartData

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["near_two_reindex", "twoPartsIso", "near_parts", "near_bldVar", "near_floorPart", "near_twoFloors"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
