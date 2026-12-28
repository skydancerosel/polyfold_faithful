import SFT.Orientation.CentreCsts
import SFT.Orientation.ChartCurveCsts

/-!
# A floor with the constants of the centre is its curves and its trivial cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

**`ChartData.IsCentreCsts.exists_factor`** is `ChartData.exists_factor_part_csts` for the restrictions of the fields `b₀` of the constants at the centre of a chart. So the coordinates of a floor in which `(v, k)` is the section `v + b₀ k`, which are used at the necks, and those in which the floor is its curves and its trivial cylinders are the same. The coordinates `ζ` of the constants at the interface do not depend on the floor.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop kerLoops)

noncomputable section

namespace SFT

open BuildingDisks CylEnd NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition ChartData SFT.Orientation SFT.Orientation.NeckSurf SFT.Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] Classical.propDecidable
attribute [local instance] ChartData.finEnds
attribute [local instance 2000] completeSpace_kerLoops

namespace ChartData

variable {X : ChartData δ} {𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u}

set_option maxHeartbeats 4000000 in
/-- **A floor with the constants `b₀` of the centre is its curves plus an isomorphism over the trivial cylinders.** `exists_factor_part_csts` for the restriction of `b₀`: in the coordinates `T`, `(v, k)` is the section `v + b₀ k`. `ζK` may be any coordinates as in `IsIfaceCoord`, so both floors may use the same. The splitting `s`, the isomorphism `T` of the variables and the orientation `levelOr s lineK (constrOr …)` are those of `floorSurfOr_csts`, for the loops `S` of the frames of the necks; the data on the curves, the operator `T'` and the word `w` are those of `hasFactor_part`. -/
theorem IsCentreCsts.exists_factor [IsEmpty (FloorNode X.B)] {𝒜 : Ambient J (SFT.Filler.emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u) [∀ i, Fintype (X.floorPart.sys i).Γ] (i : Bool) [Unique {k // X.isUpper k = i}] [∀ j, Fintype ((X.partLev i).cylPart.sys j).Γ]
    {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (hU : 𝒪.Uses 𝔉 0) {ray : X.Srf.S → E2} (hm : 𝒪.Marked ray) (hO : ∀ y : (endSystem δ X.hB).Γ, X.B.orbit y.1 = some (𝒪.at_ y)) (ho' : ∀ q p, X.B.IsCylPair q p → X.B.IsOrbitCyl p q) (hr : ∀ q p, X.B.IsCylPair q p → (ray q, ray p) ∈ X.Srf.cylAngle q p) (ht0 : 0 < X.B.top)
    -- the variations and the constraints of the part
    {V₁ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] (𝒱₁ : DomainVar (X.floorPart.surf i).j (X.floorPart.val i ⁻¹' {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z}) V₁) (hW₁ : (X.floorPart.sys i).pts ⊆ (X.floorPart.val i ⁻¹' {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z}))
    (ht : (X.partCon 𝒜 i).IsTransversal (SFT.Filler.emC X.L) (fun y => X.B.a (X.floorPart.val i y)) (fun y => X.B.u (X.floorPart.val i y))) {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut ((X.partCon 𝒜 i).conV 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 V₁) X₁)
    {τ : Orientation.Or (Orientation.zK ({k // X.isUpper k = i} → ℝ))} (hτ : conjOr (ContinuousLinearEquiv.funUnique {k // X.isUpper k = i} ℝ ℝ) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) τ = lineK)
    -- the data on the curves
    {𝓁' : FloorLevels ((X.partLev i).cylPart.sys true) {k // X.isUpper k = i}} (hfl : 𝓁'.fl = ((X.partLev i).onPart (X.partLev i).anchor_cylPart).fl) (hcyl : 𝓁'.cyl = ((X.partLev i).onPart (X.partLev i).anchor_cylPart).cyl) {P' : Type} [Fintype P'] {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] [∀ p, FiniteDimensional ℝ (N' p)] [∀ p, CompleteSpace (N' p)]
    {𝒦' : PointCon 𝓁' (Fin X.N) P' N'} (D' : PunctChoice ((X.partLev i).cylPart.sys true) J (fun y => X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val true y))) (fun y => X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val true y)))) {Z' : Set ((X.partLev i).cylPart.surf true).S} {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V'] (𝒱' : DomainVar ((X.partLev i).cylPart.surf true).j Z' V')
    (hW' : ((X.partLev i).cylPart.sys true).pts ⊆ Z') (ht' : 𝒦'.IsTransversal (SFT.Filler.emC X.L) (fun y => X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val true y))) (fun y => X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val true y)))) {X₄ : Type} [NormedAddCommGroup X₄] [NormedSpace ℝ X₄] [CompleteSpace X₄] (c' : ConstraintCut (𝒦'.conV 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) D' (le_refl 2) 0 V') X₄)
    (hZ' : Z' = (X.partLev i).cylPart.val true ⁻¹' (X.floorPart.val i ⁻¹' X.B.special) ∪ range 𝒦'.pt) (hP' : ∀ p, 𝒦'.pt p ∉ (X.partLev i).cylPart.val true ⁻¹' (X.floorPart.val i ⁻¹' X.B.special)) (hol' : holFields ((X.partLev i).cylPart.surf true).j Z' = ⊥)
    -- the operator to which the one of the curves is isomorphic
    {E₂ F₂ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] {T' : FredholmOp E₂ F₂}
    {α : LinearMap.ker (cutLevel c' (𝓁'.lev 0 (isMatched_mapBundle 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true)) (D'.fields 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true)) (le_refl 2)) : X₄ →ₗ[ℝ] {k // X.isUpper k = i} → ℝ) ≃L[ℝ] E₂} {γ : (mapBundle 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true)).sp 2 (le_refl 2) 0 ≃L[ℝ] F₂}
    (nc : Orientation.Near α γ (floorSplit 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) ((X.partLev i).cylPart.orbits (X.floorPart.orbits 𝒪 i) true).hasOrbitEnds D' (le_refl 2) 0 𝒱' 𝒦' hW' c').op T') {l₀ : List (X.floorPart.sys i).Γ} (hl : l₀.Nodup) (hl' : ∀ x, x ∈ l₀) {lA : List ((X.partLev i).cylPart.sys true).Γ} (hA : lA.Nodup) (hA' : ∀ x, x ∈ lA)
    -- the constants at the interface
    {𝒪' : OrbitData (endSystem δ X.hB).free J X.B.a X.B.u} (h𝒪 : 𝒪 = 𝒪'.ofEq (endSystem_free_eq X)) {M : ℕ} {S : Fin M → SmLoop (SumV (GWMemoir.StdE (n - 1)))} [∀ j, FiniteDimensional ℝ (kerLoops (sumCS (stdCS (n - 1))) (S j).1)] {Θ : Bool → Fin M → (mapBundle 𝒜 h.free).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 X.B.a X.B.u)}
    {x : ∀ i, Fin M → (X.floorPart.sys i).Γ} {b₀ : X.Srf.S → Csts (fun _ => sumCS (stdCS (n - 1))) S →ₗ[ℝ] ℝ × (Fin X.N → ℝ)} {c₀ : ∀ i, Csts (fun _ => sumCS (stdCS (n - 1))) S →L[ℝ] PartForm 𝒜 h i} (hb : IsCentreCsts 𝒪' Θ x b₀ c₀) {pF : (X.floorPart.sys i).Γ → Prop} [DecidablePred pF]
    (hx : Injective (x i)) (hpF : ∀ y, pF y ↔ ∃ j, x i j = y) {e₀ : Fin M ≃ SFT.Filler.Pr X.B} (hxe : ∀ j, X.floorPart.val i (x i j).1 = (nbΓ e₀ (!i) j).1) {S₀ : Fin M → SmLoop (GWMemoir.StdE (n - 1))} (hS : S = fun j => sumSmLoop (S₀ j)) (h0 : ∀ j, (0 : ℝ) ∉ SFT.specSet (SFT.Fredholm.asymOp (stdCS (n - 1)) (S₀ j).1))
    {Λ : Type} {ψ : X.Srf.S → Λ} {w : List Λ} (hw : X.IsSplitWord ψ i (fun x : ((X.partLev i).cylPart.sys true).Γ => X.floorPart.val i ((X.partLev i).cylPart.val true x.1)) lA w) :
    ∃ (e : IsExt (floorSec 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (le_refl 2) 0) (rowOp (c₀ i) (floorSec 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (le_refl 2) 0))) (T : (((sec (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) × ({y // pF y} → ℝ × ℝ)) ≃L[ℝ] (((sec (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) × Csts (fun _ => sumCS (stdCS (n - 1))) S))
      (s : ShiftSplit ((floorCut 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 pF (X.partCon 𝒜 i) T c).op (endVar 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 pF 𝒱₁ hW₁) (rowOp (c₀ i) (floorSec 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (le_refl 2) 0))) ℝ
        (LinearMap.ker (cutLevel c ((X.partLev i).lev 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2)) : X₁ →ₗ[ℝ] {k // X.isUpper k = i} → ℝ))),
      (∀ v, T.symm (v, 0) = (v, 0)) ∧
      (∀ {ζK : Csts (fun _ => sumCS (stdCS (n - 1))) S ≃L[ℝ] (IfacePair X.B → ℝ × ℝ)}, IsIfaceCoord e₀ ζK → ∀ v z (y : {y // pF y}), X.floorPart.val i y.1.1 = X.ifaceEnd i z → ζK v.2 z = (((T.symm v).2 y).1, ((T.symm v).2 y).2 * (X.floorPart.choice D₀ i y.1).A)) ∧
      (∀ v, (floorExt 𝒜 (X.floorPart.restr_map h i) (X.floorPart.restr_ends 𝒪.hasOrbitEnds i) (X.floorPart.choice D₀ i) (le_refl 2) 0 pF).1 (T.symm v) = (rowOp (c₀ i) (floorSec 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (le_refl 2) 0)).1 v) ∧
      (∀ v, Reps 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2) ((endSplit pF).symm (0, (T.symm v).2), (T.symm v).1) fun y => sev (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((le_refl 2).trans (Nat.le_succ 2)) 0 y v.1 + b₀ (X.floorPart.val i y) v.2) ∧
      (∀ x, s.toE x = (((floorSplit 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 𝒱₁ (X.partCon 𝒜 i) hW₁ c).toE x).1 default, ((floorSplit 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 𝒱₁ (X.partCon 𝒜 i) hW₁ c).toE x).2)) ∧
      ∃ l₁ : List (X.floorPart.sys i).Γ, l₁.map (fun x => ψ (X.floorPart.val i x.1)) = w ∧ l₁.Perm l₀ ∧
      Orientation.HasFactor s.op T'
        (levelOr s lineK (constrOr _ (endVar 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 pF 𝒱₁ hW₁) (sumK (vcx 𝒱₁.rot_rot) (vcx (partRot_sq (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) fun x => ¬pF x))) ((X.partCon 𝒜 i).conOr ht)
          (extOr e (mapOr 𝒜 (X.floorPart.restr_map h i) (le_refl 2) (hU.part i) hl hl') (cstsOr hS h0))))
         (glue nc (floorSurfOr 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) D' (le_refl 2) 0 𝒱' 𝒦' hW' ht' c' τ ((hU.part i).part true) hA hA')) (Weyl.koszulExp (ptPr (X.floorPart.orbits 𝒪 i) 𝔉) l₀ l₁)
        (fun x z => IsRelatedOnPart 𝒜 (X.floorPart.restr_map h i) (X.partLev i).cylPart true (X.floorPart.choice D₀ i) D' (le_refl 2) 0 (X.floorPart.val i ⁻¹' X.B.special) 𝒱₁ 𝒱' (X.partLev i) (c.incl ((floorSplit 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 𝒱₁ (X.partCon 𝒜 i) hW₁ c).incl x)) (c'.incl ((floorSplit 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) ((X.partLev i).cylPart.orbits (X.floorPart.orbits 𝒪 i) true).hasOrbitEnds D' (le_refl 2) 0 𝒱' 𝒦' hW' c').incl (α.symm z))))
        (fun f g => ∀ y ∉ ((X.partLev i).cylPart.sys true).pts, ∀ v, (mapBundle 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true)).ev (le_refl 2) 0 y (γ.symm g) v = (mapBundle 𝒜 (X.floorPart.restr_map h i)).ev (le_refl 2) 0 ((X.partLev i).cylPart.val true y) f v) (IsHolAmb ((X.partLev i).cylPart.sys false) 𝒜 (fun y => X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val false y))) (fun y => X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val false y)))) := by
  subst hS h𝒪
  have : ∀ j, CompleteSpace (kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (S₀ j)).1) := fun j => FiniteDimensional.complete ℝ _
  have hv := hb.values
  have hL := hv.choose_spec i
  have ho := (𝒪'.ofEq (endSystem_free_eq X)).hasOrbitEnds
  have H := exists_factor_part_csts 𝒜 h D₀ i hU hm hO ho' hr ht0 𝒱₁ hW₁ ht c hτ hfl hcyl D' 𝒱' hW' ht' c' hZ' hP' hol' nc hl hl' hA hA' (hv.choose i) (!i) hx hpF h0 hL.1 hL.2 hw
  refine Exists.elim H fun e H => Exists.elim H fun σ H => Exists.elim H fun T H => Exists.elim H fun s H => ?_
  refine ⟨e, T, s, fun v => (H.1 (v, 0)).trans (Prod.ext ?_ (cstRead (J₀ := fun _ => stdCS (n - 1)) (S := S₀) (X.floorPart.orbits (𝒪'.ofEq (endSystem_free_eq X)) i).hasOrbitEnds (X.floorPart.choice D₀ i) hx hpF h0).map_zero), fun hζ v z y hy => ?_, floorExt_of_reps 𝒜 (X.floorPart.restr_map h i) (X.floorPart.restr_ends ho i) (X.floorPart.choice D₀ i) (le_refl 2) 0 pF hL.1.smooth hL.2 T.symm H.2.1, H.2.1, H.2.2.1, H.2.2.2⟩
  · exact (congrArg (v + ·) σ.map_zero).trans (add_zero v)
  · rw [H.1 v]
    exact hζ.eq_cstRead ho i hx hpF hxe h0 v.2 z y hy

end ChartData

end SFT

/-! The statement is long. It is left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statement and the proof. -/
run_cmd
  for n in ["exists_factor"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
