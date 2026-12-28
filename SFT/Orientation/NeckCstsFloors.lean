import SFT.Orientation.NeckSlices
import SFT.Orientation.CstValuesRestr
import SFT.Orientation.DeltaOrientation

/-!
# The two floors with the constants of the necks

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*, §3.

The constants at the interface pairs of a building with two floors are the space `Csts` of the constant loops of the necks. On each floor `k ∈ Csts` stands for a section `ξ k` with the properties `IsCstValues`, with the form `c₀ k`.

* **`exists_floorCsts`, `ChartData.exists_partCsts`**: `floorSurfOr_csts` for a part of the building, with the hypotheses of `exists_neckSplit` and `floorOp_common` on the coordinates `T` and the operator `R = (w, k) ↦ ∂̄ w + c₀ k`.
* **`ChartData.exists_ifaceCsts`**: the coordinates `ζ = b + i A λ` of `Csts` at the interface pairs. They are the same for both floors, and the orientation of the constants is complex in them.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop kerLoops)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation SFT.Orientation.NeckSurf

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

/-! ## 1. One floor -/

section Floor

set_option maxHeartbeats 1600000

variable {X : NodedSurface} {W : EndSystem X} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒜 : Ambient J Φ} {a : X.S → ℝ} {u : X.S → Q} {h : W.IsSmoothCylMap J.Jtilde a u} [Fintype W.Γ] {𝒪 : OrbitData W J a u} (D₀ : PunctChoice W J a u)
  {M : ℕ} {S : Fin M → SmLoop (GWMemoir.StdE (n - 1))} [∀ j, FiniteDimensional ℝ (kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (S j)).1)] [∀ j, CompleteSpace (kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (S j)).1)]
  {p : W.Γ → Prop} [DecidablePred p] {x : Fin M → W.Γ} (hx : Injective x) (hp : ∀ y, p y ↔ ∃ j, x j = y) (h0 : ∀ j, (0 : ℝ) ∉ SFT.specSet (SFT.Fredholm.asymOp (stdCS (n - 1)) (S j).1))
  {L : LimFrames 𝒜 h 𝒪} {b : Bool} {ξ : Csts (fun _ => sumCS (stdCS (n - 1))) (fun j => sumSmLoop (S j)) →ₗ[ℝ] X.S → ℝ × (ι → ℝ)} (hξ : IsCstValues L x b ξ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
  {c₀ : Csts (fun _ => sumCS (stdCS (n - 1))) (fun j => sumSmLoop (S j)) →L[ℝ] (mapBundle 𝒜 h).sp ℓ hℓ m} (hc : ∀ k y, (mapBundle 𝒜 h).ev hℓ m y (c₀ k) = (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (ξ k) y)
  {Z : Set X.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar X.j Z V) {I : Type} [Fintype I] [DecidableEq I] [Unique I] {𝓁 : FloorLevels W I} {P : Type} [Fintype P]
  {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] (𝒦 : PointCon 𝓁 ι P N) (hW : W.pts ⊆ Z) (ht : 𝒦.IsTransversal Φ a u)
  {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁) (τ : Or (Orientation.zK (I → ℝ)))
  [DecidableEq W.Γ] {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hU : 𝒪.Uses 𝔉 m) {l : List W.Γ} (hl : l.Nodup) (hl' : ∀ y, y ∈ l)

include hξ hc in
/-- `floorSurfOr_csts` with the properties of the coordinates `T`: they are the identity on the sections, and take the operator with the constants to `(w, k) ↦ ∂̄ w + c₀ k`. -/
theorem exists_floorCsts :
    ∃ (e : IsExt (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m) (rowOp c₀ (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m)))
      (T : (((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × ({y // p y} → ℝ × ℝ)) ≃L[ℝ] (((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Csts (fun _ => sumCS (stdCS (n - 1))) (fun j => sumSmLoop (S j)))),
      (∀ v, T.symm (v, 0) = (v, 0)) ∧ (∀ v, (T.symm v).2 = cstRead (J₀ := fun _ => stdCS (n - 1)) (S := S) 𝒪.hasOrbitEnds D₀ hx hp h0 v.2) ∧
      (∀ v, Reps m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ ((endSplit p).symm (0, (T.symm v).2), (T.symm v).1) fun y => sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y v.1 + ξ v.2 y) ∧
      (∀ v, (floorExt 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m p).1 (T.symm v) = (rowOp c₀ (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m)).1 v) ∧
      ∃ (s : ShiftSplit ((floorCut 𝒜 h D₀ hℓ m p 𝒦 T c).op (endVar 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m p 𝒱 hW) (rowOp c₀ (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m))) ℝ (CutPair.Ker c (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ)))
        (k : ∀ y, s.op.1 (ContinuousLinearEquiv.refl ℝ _ y) = ContinuousLinearEquiv.refl ℝ _ ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c).op.1 y)),
        (∀ x, s.toE x = (((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c).toE x).1 default, ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c).toE x).2)) ∧
        conjOr (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) k (floorSurfOr 𝒜 h D₀ hℓ m 𝒱 𝒦 hW ht c τ hU hl hl') = levelOr s (conjOr (ContinuousLinearEquiv.funUnique I ℝ ℝ) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) τ)
          (constrOr _ (endVar 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m p 𝒱 hW) (sumK (vcx 𝒱.rot_rot) (vcx (partRot_sq 𝒪.hasOrbitEnds D₀ fun x => ¬p x))) (𝒦.conOr ht)
            (extOr e (mapOr 𝒜 h hℓ hU hl hl') (piK (K := fun j => kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (S j)).1) fun j => cstOr (J₀ := stdCS (n - 1)) (S := S j) (h0 j)))) := by
  obtain ⟨e, σ, T, s, k, t1, t2, t3, t4⟩ := floorSurfOr_csts D₀ hx hp h0 hξ hℓ m 𝒱 𝒦 hW ht c τ hU hl hl' hc
  refine ⟨e, T, fun v => ?_, fun v => congrArg Prod.snd (t1 v), t2, ?_, s, k, t3, t4⟩
  · refine (t1 (v, 0)).trans (Prod.ext ?_ (cstRead (J₀ := fun _ => stdCS (n - 1)) (S := S) 𝒪.hasOrbitEnds D₀ hx hp h0).map_zero)
    exact (congrArg (v + ·) σ.map_zero).trans (add_zero v)
  · exact floorExt_of_reps 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m p hξ.smooth hc T.symm t2

end Floor

/-! ## 2. The parts of a building -/

namespace ChartData

set_option maxHeartbeats 1600000

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} [Fintype (endSystem δ X.hB).Γ] [∀ i, Fintype (X.floorPart.sys i).Γ] {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u}
  {𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u} {p : ∀ i, (X.floorPart.surf i).S}
  {𝒱 : DomainVar X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar} {hs : 𝒱.IsDivided X.floorPart}
  {pF : ∀ i, (X.floorPart.sys i).Γ → Prop} [∀ i, DecidablePred (pF i)]
  -- the necks: the orbits, and the punctures on the two parts
  {M : ℕ} {S : Fin M → SmLoop (GWMemoir.StdE (n - 1))} [∀ j, FiniteDimensional ℝ (kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (S j)).1)] [∀ j, CompleteSpace (kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (S j)).1)]
  {x : ∀ i, Fin M → (X.floorPart.sys i).Γ} (hx : ∀ i, Injective (x i)) (hp : ∀ i y, pF i y ↔ ∃ j, x i j = y) (h0 : ∀ j, (0 : ℝ) ∉ SFT.specSet (SFT.Fredholm.asymOp (stdCS (n - 1)) (S j).1))

/-- **A part of the building with the constants of the necks.** `T` are the coordinates of the pairs of a section and the constants at the interface; they are the identity on the sections, and take the operator with the constants to `R = (w, k) ↦ ∂̄ w + c₀ k`. The splitting `s` by the shift is the one of the part, and its orientation is that of the part. -/
theorem exists_partCsts (i : Bool) [Unique {k // X.isUpper k = i}] {L : LimFrames 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i)} {b : Bool} {ξ : Csts (fun _ => sumCS (stdCS (n - 1))) (fun j => sumSmLoop (S j)) →ₗ[ℝ] (X.floorPart.surf i).S → ℝ × (Fin X.N → ℝ)} (hξ : IsCstValues L (x i) b ξ)
    {c₀ : Csts (fun _ => sumCS (stdCS (n - 1))) (fun j => sumSmLoop (S j)) →L[ℝ] PartForm 𝒜 h i} (hc : ∀ k y, (mapBundle 𝒜 (X.floorPart.restr_map h i)).ev (le_refl 2) 0 y (c₀ k) = (mapBundle 𝒜 (X.floorPart.restr_map h i)).cr (mapTerm 𝒜 (fun y => X.B.a (X.floorPart.val i y)) fun y => X.B.u (X.floorPart.val i y)) (ξ k) y)
    {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut (partConV 𝒜 h D₀ 𝒱 i) X₁) (τ : Or (Orientation.zK ({k // X.isUpper k = i} → ℝ)))
    [DecidableEq (X.floorPart.sys i).Γ] {d : WeightSelector J} {𝔉 : OrbitFrames d 2} (hU : (X.floorPart.orbits 𝒪 i).Uses 𝔉 0) {l : List (X.floorPart.sys i).Γ} (hl : l.Nodup) (hl' : ∀ y, y ∈ l) :
    ∃ (e : IsExt (floorSec 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (le_refl 2) 0) (rowOp c₀ (floorSec 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (le_refl 2) 0)))
      (T : (PartSec 𝒜 h i × ({y // pF i y} → ℝ × ℝ)) ≃L[ℝ] (PartSec 𝒜 h i × Csts (fun _ => sumCS (stdCS (n - 1))) (fun j => sumSmLoop (S j)))),
      (∀ v, T.symm (v, 0) = (v, 0)) ∧ (∀ v, (T.symm v).2 = cstRead (p := pF i) (J₀ := fun _ => stdCS (n - 1)) (S := S) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) (hx i) (hp i) h0 v.2) ∧
      (∀ v, Reps 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2) ((endSplit (pF i)).symm (0, (T.symm v).2), (T.symm v).1) fun y => sev (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (Nat.le_succ 2) 0 y v.1 + ξ v.2 y) ∧
      (∀ v, (floorExt 𝒜 (X.floorPart.restr_map h i) (X.floorPart.restr_ends 𝒪.hasOrbitEnds i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (pF i)).1 (T.symm v) = (rowOp c₀ (floorSec 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (le_refl 2) 0)).1 v) ∧
      ∃ (s : ShiftSplit ((floorCut 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (pF i) (X.partCon 𝒜 i) T c).op (endVar 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 (pF i) (partVar p hs i) (pts_part X.floorPart pts_subset_markedB i))
          (rowOp c₀ (floorSec 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (le_refl 2) 0))) ℝ (PartKer D₀ 𝒱 i c))
        (k : ∀ y, s.op.1 (ContinuousLinearEquiv.refl ℝ _ y) = ContinuousLinearEquiv.refl ℝ _ ((partSplit 𝒪.hasOrbitEnds p hs i c).op.1 y)),
        (∀ x, s.toE x = (((partSplit 𝒪.hasOrbitEnds p hs i c).toE x).1 default, ((partSplit 𝒪.hasOrbitEnds p hs i c).toE x).2)) ∧
        conjOr (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) k (floorSurfOr 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (partVar p hs i) (X.partCon 𝒜 i) (pts_part X.floorPart pts_subset_markedB i) ((X.pointCon 𝒜).isTransversal_restr 𝒜 h X.floorPart X.mem_floorPart (X.pointCon_isTransversal 𝒜 h) i) c τ hU hl hl') =
          levelOr s (conjOr (ContinuousLinearEquiv.funUnique {k // X.isUpper k = i} ℝ ℝ) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) τ)
            (constrOr _ (endVar 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 (pF i) (partVar p hs i) (pts_part X.floorPart pts_subset_markedB i)) (sumK (vcx (partVar p hs i).rot_rot) (vcx (partRot_sq (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) fun x => ¬pF i x)))
              ((X.partCon 𝒜 i).conOr ((X.pointCon 𝒜).isTransversal_restr 𝒜 h X.floorPart X.mem_floorPart (X.pointCon_isTransversal 𝒜 h) i))
              (extOr e (mapOr 𝒜 (X.floorPart.restr_map h i) (le_refl 2) hU hl hl') (piK (K := fun j => kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (S j)).1) fun j => cstOr (J₀ := stdCS (n - 1)) (S := S j) (h0 j)))) := by
  have key := exists_floorCsts (X.floorPart.choice D₀ i) (hx i) (hp i) h0 hξ (le_refl 2) 0 hc (partVar p hs i) (X.partCon 𝒜 i) (pts_part X.floorPart pts_subset_markedB i) ((X.pointCon 𝒜).isTransversal_restr 𝒜 h X.floorPart X.mem_floorPart (X.pointCon_isTransversal 𝒜 h) i) c τ hU hl hl'
  exact key

/-- **The coordinates of the constants at the interface pairs.** `e` names the necks by the pairs `(lower point, upper point)`. The coordinate `ζ = b + i A λ` is the same for the punctures of both floors, and the orientation of the constants of the necks is the complex one. -/
theorem exists_ifaceCsts [Fintype (IfacePair X.B)] (e : IfacePair X.B ≃ Fin M) (he₂ : ∀ z, X.floorPart.val true (x true (e z)).1 = z.1.2) (he₁ : ∀ z, X.floorPart.val false (x false (e z)).1 = z.1.1) :
    ∃ ζK : Csts (fun _ => sumCS (stdCS (n - 1))) (fun j => sumSmLoop (S j)) ≃L[ℝ] (IfacePair X.B → ℝ × ℝ),
      (∀ k z (y : {y // pF true y}), X.floorPart.val true y.1.1 = z.1.2 → ζK k z = ((cstRead (p := pF true) (J₀ := fun _ => stdCS (n - 1)) (S := S) (X.floorPart.orbits 𝒪 true).hasOrbitEnds (X.floorPart.choice D₀ true) (hx true) (hp true) h0 k y).1,
        (cstRead (p := pF true) (J₀ := fun _ => stdCS (n - 1)) (S := S) (X.floorPart.orbits 𝒪 true).hasOrbitEnds (X.floorPart.choice D₀ true) (hx true) (hp true) h0 k y).2 * (X.floorPart.choice D₀ true y.1).A)) ∧
      (∀ k z (y : {y // pF false y}), X.floorPart.val false y.1.1 = z.1.1 → ζK k z = ((cstRead (p := pF false) (J₀ := fun _ => stdCS (n - 1)) (S := S) (X.floorPart.orbits 𝒪 false).hasOrbitEnds (X.floorPart.choice D₀ false) (hx false) (hp false) h0 k y).1,
        (cstRead (p := pF false) (J₀ := fun _ => stdCS (n - 1)) (S := S) (X.floorPart.orbits 𝒪 false).hasOrbitEnds (X.floorPart.choice D₀ false) (hx false) (hp false) h0 k y).2 * (X.floorPart.choice D₀ false y.1).A)) ∧
      conjOr ζK (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv ζK) (piK (K := fun j => kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (S j)).1) fun j => cstOr (J₀ := stdCS (n - 1)) (S := S j) (h0 j)) = vcx (rotK_sq (IfacePair X.B)) := by
  let e₂ : IfacePair X.B ≃ {y // pF true y} := e.trans (Equiv.ofBijective (fun j => ⟨x true j, (hp true _).2 ⟨j, rfl⟩⟩) ⟨fun j j' hj => hx true (congrArg Subtype.val hj), fun y => ((hp true y.1).1 y.2).imp fun _ hj => Subtype.ext hj⟩)
  have key : ∀ (k : Csts (fun _ => sumCS (stdCS (n - 1))) (fun j => sumSmLoop (S j))) z, ∀ t, (k (e z)).1 t = (SFT.Fredholm.sumE (GWMemoir.StdE (n - 1))).symm (⟨(cstZeta (J₀ := fun _ => stdCS (n - 1)) (S := S) (X.floorPart.orbits 𝒪 true).hasOrbitEnds (X.floorPart.choice D₀ true) (hx true) (hp true) h0 e₂ k z).1,
      (cstZeta (J₀ := fun _ => stdCS (n - 1)) (S := S) (X.floorPart.orbits 𝒪 true).hasOrbitEnds (X.floorPart.choice D₀ true) (hx true) (hp true) h0 e₂ k z).2⟩, 0) := fun k z t => cstZeta_spec (J₀ := fun _ => stdCS (n - 1)) (S := S) (X.floorPart.orbits 𝒪 true).hasOrbitEnds (X.floorPart.choice D₀ true) (hx true) (hp true) h0 e₂ k z rfl t
  refine ⟨cstZeta (J₀ := fun _ => stdCS (n - 1)) (S := S) (X.floorPart.orbits 𝒪 true).hasOrbitEnds (X.floorPart.choice D₀ true) (hx true) (hp true) h0 e₂, fun k z y hy => ?_, fun k z y hy => ?_, conjOr_cstZeta (J₀ := fun _ => stdCS (n - 1)) (S := S) (X.floorPart.orbits 𝒪 true).hasOrbitEnds (X.floorPart.choice D₀ true) (hx true) (hp true) h0 e₂⟩
  · have h1 : y = e₂ z := Subtype.ext (Subtype.ext (pval_injective (hU := X.floorPart.closed true) (hy.trans (he₂ z).symm)))
    subst h1
    rfl
  · have h1 : y = ⟨x false (e z), (hp false _).2 ⟨e z, rfl⟩⟩ := Subtype.ext (Subtype.ext (pval_injective (hU := X.floorPart.closed false) (hy.trans (he₁ z).symm)))
    subst h1
    have h2 := (key k z 0).symm.trans (cstRead_spec (p := pF false) (J₀ := fun _ => stdCS (n - 1)) (S := S) (X.floorPart.orbits 𝒪 false).hasOrbitEnds (X.floorPart.choice D₀ false) (hx false) (hp false) h0 k (e z) 0)
    have h3 := congrArg Prod.fst ((SFT.Fredholm.sumE (GWMemoir.StdE (n - 1))).symm.injective h2)
    exact Prod.ext (congrArg Complex.re h3) (congrArg Complex.im h3)

end ChartData

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["exists_floorCsts", "exists_partCsts", "exists_ifaceCsts"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
