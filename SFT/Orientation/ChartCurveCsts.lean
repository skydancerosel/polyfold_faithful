import SFT.Orientation.ChartCurveFactor
import SFT.Orientation.NeckSlices

/-!
# The floors of the building at the centre of a chart in the form for the gluing

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8 and Proposition 1.7.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 15 and §18.3–18.4.

For the gluing at the interface the operator of a floor has the variables `(v, c, w, k)`, with the constants `k` at the interface, and the orientation `levelOr s lineK (constrOr …)`.

* **`ChartData.exists_factor_part_csts`**: in this form a floor of the building at the centre of a chart is its curves plus an isomorphism over the trivial cylinders. For the upper and for the lower floor this is the relation of the orientations of the floors to those of the two curves.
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

namespace ChartData

variable {X : ChartData δ} {𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u}

set_option maxHeartbeats 4000000 in
/-- **A floor in the form for the gluing is its curves plus an isomorphism over the trivial cylinders.** The splitting `s`, the isomorphism `T` of the variables and the orientation `levelOr s lineK (constrOr …)` are those of `floorSurfOr_csts`; the data on the curves, the operator `T'` and the word `w` are those of `hasFactor_part`. -/
theorem exists_factor_part_csts (𝒜 : Ambient J (SFT.Filler.emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u) [∀ i, Fintype (X.floorPart.sys i).Γ] (i : Bool) [Unique {k // X.isUpper k = i}] [∀ j, Fintype ((X.partLev i).cylPart.sys j).Γ]
    {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (hU : 𝒪.Uses 𝔉 0) {ray : X.Srf.S → E2} (hm : 𝒪.Marked ray) (hO : ∀ y : (endSystem δ X.hB).Γ, X.B.orbit y.1 = some (𝒪.at_ y)) (ho : ∀ q p, X.B.IsCylPair q p → X.B.IsOrbitCyl p q) (hr : ∀ q p, X.B.IsCylPair q p → (ray q, ray p) ∈ X.Srf.cylAngle q p) (ht0 : 0 < X.B.top)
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
    (L : LimFrames 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i)) {N₀ : ℕ} {x : Fin N₀ → (X.floorPart.sys i).Γ} (b : Bool) {S : Fin N₀ → SmLoop (GWMemoir.StdE (n - 1))} [∀ j, FiniteDimensional ℝ (kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (S j)).1)] [∀ j, CompleteSpace (kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (S j)).1)]
    {pF : (X.floorPart.sys i).Γ → Prop} [DecidablePred pF] (hx : Injective x) (hpF : ∀ y, pF y ↔ ∃ j, x j = y) (h0 : ∀ j, (0 : ℝ) ∉ SFT.specSet (SFT.Fredholm.asymOp (stdCS (n - 1)) (S j).1)) {ξ : Csts (fun _ => sumCS (stdCS (n - 1))) (fun j => sumSmLoop (S j)) →ₗ[ℝ] (X.floorPart.surf i).S → ℝ × (Fin X.N → ℝ)} (hξ : IsCstValues L x b ξ)
    {c₀ : Csts (fun _ => sumCS (stdCS (n - 1))) (fun j => sumSmLoop (S j)) →L[ℝ] (mapBundle 𝒜 (X.floorPart.restr_map h i)).sp 2 (le_refl 2) 0} (hc : ∀ k y, (mapBundle 𝒜 (X.floorPart.restr_map h i)).ev (le_refl 2) 0 y (c₀ k) = (mapBundle 𝒜 (X.floorPart.restr_map h i)).cr (mapTerm 𝒜 (fun y => X.B.a (X.floorPart.val i y)) (fun y => X.B.u (X.floorPart.val i y))) (ξ k) y)
    {Λ : Type} {ψ : X.Srf.S → Λ} {w : List Λ} (hw : X.IsSplitWord ψ i (fun x : ((X.partLev i).cylPart.sys true).Γ => X.floorPart.val i ((X.partLev i).cylPart.val true x.1)) lA w) :
    ∃ (e : IsExt (floorSec 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (le_refl 2) 0) (rowOp c₀ (floorSec 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (le_refl 2) 0))) (σ : Csts (fun _ => sumCS (stdCS (n - 1))) (fun j => sumSmLoop (S j)) →L[ℝ] (sec (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) (T : (((sec (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) × ({y // pF y} → ℝ × ℝ)) ≃L[ℝ] (((sec (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) × Csts (fun _ => sumCS (stdCS (n - 1))) (fun j => sumSmLoop (S j))))
      (s : ShiftSplit ((floorCut 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 pF (X.partCon 𝒜 i) T c).op (endVar 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 pF 𝒱₁ hW₁) (rowOp c₀ (floorSec 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (le_refl 2) 0))) ℝ
        (LinearMap.ker (cutLevel c ((X.partLev i).lev 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2)) : X₁ →ₗ[ℝ] {k // X.isUpper k = i} → ℝ))),
      (∀ v, T.symm v = (v.1 + σ v.2, cstRead (J₀ := fun _ => stdCS (n - 1)) (S := S) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) hx hpF h0 v.2)) ∧
      (∀ v, Reps 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2) ((endSplit pF).symm (0, (T.symm v).2), (T.symm v).1) fun y => sev (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((le_refl 2).trans (Nat.le_succ 2)) 0 y v.1 + ξ v.2 y) ∧
      (∀ x, s.toE x = (((floorSplit 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 𝒱₁ (X.partCon 𝒜 i) hW₁ c).toE x).1 default, ((floorSplit 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 𝒱₁ (X.partCon 𝒜 i) hW₁ c).toE x).2)) ∧
      ∃ l₁ : List (X.floorPart.sys i).Γ, l₁.map (fun x => ψ (X.floorPart.val i x.1)) = w ∧ l₁.Perm l₀ ∧
      Orientation.HasFactor s.op T'
        (levelOr s lineK (constrOr _ (endVar 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 pF 𝒱₁ hW₁) (sumK (vcx 𝒱₁.rot_rot) (vcx (partRot_sq (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) fun x => ¬pF x))) ((X.partCon 𝒜 i).conOr ht)
          (extOr e (mapOr 𝒜 (X.floorPart.restr_map h i) (le_refl 2) (hU.part i) hl hl') (piK (K := fun j => kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (S j)).1) fun j => cstOr (J₀ := stdCS (n - 1)) (S := S j) (h0 j)))))
         (glue nc (floorSurfOr 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) D' (le_refl 2) 0 𝒱' 𝒦' hW' ht' c' τ ((hU.part i).part true) hA hA')) (Weyl.koszulExp (ptPr (X.floorPart.orbits 𝒪 i) 𝔉) l₀ l₁)
        (fun x z => IsRelatedOnPart 𝒜 (X.floorPart.restr_map h i) (X.partLev i).cylPart true (X.floorPart.choice D₀ i) D' (le_refl 2) 0 (X.floorPart.val i ⁻¹' X.B.special) 𝒱₁ 𝒱' (X.partLev i) (c.incl ((floorSplit 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 𝒱₁ (X.partCon 𝒜 i) hW₁ c).incl x)) (c'.incl ((floorSplit 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) ((X.partLev i).cylPart.orbits (X.floorPart.orbits 𝒪 i) true).hasOrbitEnds D' (le_refl 2) 0 𝒱' 𝒦' hW' c').incl (α.symm z))))
        (fun f g => ∀ y ∉ ((X.partLev i).cylPart.sys true).pts, ∀ v, (mapBundle 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true)).ev (le_refl 2) 0 y (γ.symm g) v = (mapBundle 𝒜 (X.floorPart.restr_map h i)).ev (le_refl 2) 0 ((X.partLev i).cylPart.val true y) f v) (IsHolAmb ((X.partLev i).cylPart.sys false) 𝒜 (fun y => X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val false y))) (fun y => X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val false y)))) := by
  have H := floorSurfOr_csts (𝒪 := X.floorPart.orbits 𝒪 i) (X.floorPart.choice D₀ i) hx hpF h0 hξ (le_refl 2) 0 𝒱₁ (X.partCon 𝒜 i) hW₁ ht c τ (hU.part i) hl hl' hc
  refine Exists.elim H fun e H => Exists.elim H fun σ H => Exists.elim H fun T H => Exists.elim H fun s H => Exists.elim H fun k H => ?_
  have H4 := H.2.2.2.trans (congrArg (fun t => levelOr s t _) hτ)
  have F := hasFactor_part 𝒜 h D₀ i hU hm hO ho hr ht0 𝒱₁ hW₁ ht c τ hfl hcyl D' 𝒱' hW' ht' c' hZ' hP' hol' nc hl hl' hA hA' k H4 hw
  exact ⟨e, σ, T, s, H.1, H.2.1, H.2.2.1, F⟩

end ChartData

end SFT

/-! The statement of `exists_factor_part_csts` is long. It is left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statement and the proof. -/
run_cmd
  for n in ["exists_factor_part_csts"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
