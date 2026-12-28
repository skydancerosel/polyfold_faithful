import SFT.Orientation.NeckSlices
import SFT.Orientation.StackRead

/-!
# The stabilization of the centre in the coordinates of the two floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15, §18.3.

At a building with two floors and without nodes the orientation of the matched pair of floors is read by a stabilization on `(sections of the lower floor × sections of the upper floor) × K`. The stabilization which exists at the centre is given on `K × (sections at the centre)`.

* `centreForm`, `exists_centreSec`: the coordinates of the forms and of the sections by those of the two floors.
* `centreStab`: the stabilization of the centre in these coordinates; its forms in the coordinates `twoFloorsF` are the forms at the centre (`valE_symm_centreStab`).
* **`centreStab_common`**: on a pair of sections with equal constants the conditions are the sums of the values of the direction at the building which belongs to the pair, if the constants of both floors are given by the field `b₀` of the centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure FrozenBase LocalFamily Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler SecCoord RetractBundle SFT.Orientation Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

/-! ## 1. The stabilization of the centre in the coordinates of the two floors -/

/-- Without nodal pairs there are no values at the nodes. -/
theorem subsingleton_nodVal {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} (hB : B.IsMatched) (h : ∀ p, p ∉ W.D) : Subsingleton B.nodVal := by
  obtain ⟨x, -, e, -⟩ := B.exists_nodValEquiv hB
  have : IsEmpty W.D := ⟨fun p => h _ p.2⟩
  exact e.toEquiv.subsingleton

namespace ChartData

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} [Fintype (endSystem δ X.hB).Γ] [∀ i, Fintype (X.floorPart.sys i).Γ]
  {K A₀ B₀ : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]

variable (𝒜 h) in
/-- The sections at the centre without values at the nodes. -/
abbrev FreeSec : Type := (sec (isMatched_mapBundle 𝒜 h.free) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0

variable (𝒜 h) in
/-- **The forms of the two floors as forms at the centre**, the upper floor first. -/
def centreForm : (PartForm 𝒜 h true × PartForm 𝒜 h false) ≃L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 := (twoPartsForm (𝒜 := 𝒜) (h := h)).symm.trans (frI 𝒜 h).symm

/-- **The stabilization `𝒮` of the centre in the coordinates of the two floors**, as in `read_stackMatchOr`. `α` are the coordinates of the sections. -/
def centreStab (α : (PartSec 𝒜 h true × PartSec 𝒜 h false) ≃L[ℝ] FreeSec 𝒜 h) (𝒮 : Stab (K × FreeSec 𝒜 h) (((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) A₀ B₀) : Stab ((PartSec 𝒜 h false × PartSec 𝒜 h true) × K) (PartForm 𝒜 h false × PartForm 𝒜 h true) A₀ B₀ :=
  𝒮.pull (stackExtE K α) ((ContinuousLinearEquiv.prodComm ℝ _ _).trans (centreForm 𝒜 h))

/-- **The forms of `centreStab`** in the coordinates `twoFloorsF` are the forms of the centre. -/
theorem valE_symm_centreStab (α : (PartSec 𝒜 h true × PartSec 𝒜 h false) ≃L[ℝ] FreeSec 𝒜 h) (𝒮 : Stab (K × FreeSec 𝒜 h) (((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) A₀ B₀) (x : A₀) :
    (valE (twoFloorsF 𝒜 h)).symm ((centreStab α 𝒮).c x) = frI 𝒜 h (𝒮.c x) := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  rfl

theorem centreStab_π (α : (PartSec 𝒜 h true × PartSec 𝒜 h false) ≃L[ℝ] FreeSec 𝒜 h) (𝒮 : Stab (K × FreeSec 𝒜 h) (((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) A₀ B₀) (m) : (centreStab α 𝒮).π m = 𝒮.π (m.2, α (m.1.2, m.1.1)) := rfl

/-- The conditions of `centreStab`, if the values at the points are known. -/
theorem centreStab_of_values {ι : Type} [Fintype ι] {b₀ : X.Srf.S → K →ₗ[ℝ] ℝ × (Fin X.N → ℝ)} {α : (PartSec 𝒜 h true × PartSec 𝒜 h false) ≃L[ℝ] FreeSec 𝒜 h} {𝒮 : Stab (K × FreeSec 𝒜 h) (((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) A₀ B₀} {x : ι → X.Srf.S} {f : ι → ℝ × (Fin X.N → ℝ) →L[ℝ] B₀}
    (hπ : ∀ k ξ, 𝒮.π (k, ξ) = ∑ j, f j (sev (isMatched_mapBundle 𝒜 h.free) (le_rfl.trans (Nat.le_succ 2)) 0 (x j) ξ + b₀ (x j) k)) (m : (PartSec 𝒜 h false × PartSec 𝒜 h true) × K) {F : ι → ℝ × (Fin X.N → ℝ)}
    (hF : ∀ j, sev (isMatched_mapBundle 𝒜 h.free) (le_rfl.trans (Nat.le_succ 2)) 0 (x j) (α (m.1.2, m.1.1)) + b₀ (x j) m.2 = F j) : (centreStab α 𝒮).π m = ∑ j, f j (F j) := by
  rw [centreStab_π, hπ]
  exact Finset.sum_congr rfl fun j _ => congrArg (f j) (hF j)

/-- A property of the points of `X` holds if it holds on each part. -/
theorem forall_floorPart {P : X.Srf.S → Prop} (h : ∀ i z, P (X.floorPart.val i z)) (x : X.Srf.S) : P x := by
  obtain ⟨i, z, rfl⟩ := X.floorPart.exists_val x
  exact h i z

/-- **The coordinates `α` exist** at a building without nodes. -/
theorem exists_centreSec [IsEmpty (FloorNode X.B)] : ∃ α : (PartSec 𝒜 h true × PartSec 𝒜 h false) ≃L[ℝ] FreeSec 𝒜 h,
    ∀ (w : ∀ i, PartSec 𝒜 h i) i z, sev (isMatched_mapBundle 𝒜 h.free) (le_rfl.trans (Nat.le_succ 2)) 0 (X.floorPart.val i z) (α (w true, w false)) = sev (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (Nat.le_succ 2) 0 z (w i) := by
  have hs : Subsingleton (mapBundle 𝒜 h).nodVal := subsingleton_nodVal (isMatched_mapBundle 𝒜 h) fun p hp => isEmptyElim (⟨p, hp⟩ : FloorNode X.B)
  let β : FreeSec 𝒜 h ≃L[ℝ] (sec (isMatched_mapBundle 𝒜 h) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0 :=
    ((ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.inr ℝ (mapBundle 𝒜 h).nodVal (FreeSec 𝒜 h)) (ContinuousLinearMap.snd ℝ _ _) (fun _ => rfl) (fun _ => Prod.ext (Subsingleton.elim _ _) rfl))).trans
      (EndBundle.splitNodes (isMatched_mapBundle 𝒜 h) (le_rfl.trans (Nat.le_succ 2)) 0)
  have hβ : ∀ v y, sev (isMatched_mapBundle 𝒜 h) (le_rfl.trans (Nat.le_succ 2)) 0 y (β v) = sev (isMatched_mapBundle 𝒜 h.free) (le_rfl.trans (Nat.le_succ 2)) 0 y v := fun v y => by
    refine (EndBundle.splitNodes_sev (isMatched_mapBundle 𝒜 h) (le_rfl.trans (Nat.le_succ 2)) 0 0 v y).trans ?_
    rw [map_zero]; exact add_zero _
  refine ⟨((isSplit_map 𝒜 h X.floorPart).secU (isMatched_mapBundle 𝒜 h) (fun _ => isMatched_mapBundle 𝒜 _) (le_rfl.trans (Nat.le_succ 2)) 0).trans β.symm, fun w i z => ?_⟩
  rw [← hβ]
  refine (congrArg _ (β.apply_symm_apply _)).trans (((isSplit_map 𝒜 h X.floorPart).secS_apply (isMatched_mapBundle 𝒜 h) (fun _ => isMatched_mapBundle 𝒜 _) _ _ i z).trans ?_)
  cases i <;> rfl

/-! ## 2. The conditions on the common elements -/

section Common

set_option maxHeartbeats 1600000

variable {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u} {ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u} {p : ∀ i, (X.floorPart.surf i).S}
  {𝒱 : DomainVar X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar} {hs : 𝒱.IsDivided X.floorPart}
  {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] {c : ConstraintCut ((X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar) X₁}
  {X₂ X₃ : Type} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [CompleteSpace X₃] {c₂ : ConstraintCut (partConV 𝒜 h D₀ 𝒱 true) X₂} {c₁ : ConstraintCut (partConV 𝒜 h D₀ 𝒱 false) X₃}
  {pF : ∀ i, (X.floorPart.sys i).Γ → Prop} [∀ i, DecidablePred (pF i)] [CompleteSpace K] [∀ i, Unique {k // X.isUpper k = i}] [IsEmpty (FloorNode X.B)]
  {T : ∀ i, (PartSec 𝒜 h i × ({y // pF i y} → ℝ × ℝ)) ≃L[ℝ] (PartSec 𝒜 h i × K)} {R : ∀ i, FredholmOp (PartSec 𝒜 h i × K) (PartForm 𝒜 h i)}
  {B₂ : (𝒱.partV X.floorPart true × ({x // ¬pF true x} → ℝ × ℝ)) →L[ℝ] PartForm 𝒜 h true} {B₁ : (𝒱.partV X.floorPart false × ({x // ¬pF false x} → ℝ × ℝ)) →L[ℝ] PartForm 𝒜 h false}
  (s₂ : ShiftSplit ((partCut T true c₂).op B₂ (R true)) ℝ (PartKer D₀ 𝒱 true c₂)) (s₁ : ShiftSplit ((partCut T false c₁).op B₁ (R false)) ℝ (PartKer D₀ 𝒱 false c₁))
  (hs₂ : ∀ x, s₂.toE x = (((partSplit ho p hs true c₂).toE x).1 default, ((partSplit ho p hs true c₂).toE x).2)) (hs₁ : ∀ x, s₁.toE x = (((partSplit ho p hs false c₁).toE x).1 default, ((partSplit ho p hs false c₁).toE x).2))
  {hD : CutVanishes D₀ X.condPts} {ht : X.B.top = 1} {N : (KSrc X 𝒜 h) 0 →L[ℝ] (KSrc X 𝒜 h) 0} {hN : ∀ q, N (N q) = 0} (hNp : ∀ q, (N q).1.1 = 0 ∧ (N q).2 = 0 ∧ SecSp.par (secO (N q)) = 0)
  {C : SecCoord X 𝒜 h} (hNd : ∀ q, ∀ y ∉ (endSystem δ X.hB).pts, dTot C (kcen X 𝒜 h) y q = fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y (X.lamOp 𝒜 h (q + N q)).2)
  {b₀ : X.Srf.S → K →ₗ[ℝ] ℝ × (Fin X.N → ℝ)}
  -- the constants of the two floors are given by the field `b₀` of the centre
  (hRep : ∀ i v, Reps 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2) ((endSplit (pF i)).symm (0, ((T i).symm v).2), ((T i).symm v).1)
    fun z => sev (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (Nat.le_succ 2) 0 z v.1 + b₀ (X.floorPart.val i z) v.2)
  {α : (PartSec 𝒜 h true × PartSec 𝒜 h false) ≃L[ℝ] FreeSec 𝒜 h}
  (hα : ∀ (w : ∀ i, PartSec 𝒜 h i) i z, sev (isMatched_mapBundle 𝒜 h.free) (le_rfl.trans (Nat.le_succ 2)) 0 (X.floorPart.val i z) (α (w true, w false)) = sev (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (Nat.le_succ 2) 0 z (w i))

set_option maxHeartbeats 1600000

include hs₂ hs₁ hNp hNd hRep hα in
/-- **The values of a pair of sections with equal constants**: the section with the constants `k` at the centre has the values of the field of the direction `s⁻¹ (0, y)`. -/
theorem value_common {y : PartKer D₀ 𝒱 true c₂ × PartKer D₀ 𝒱 false c₁} (hy : IsCommon s₂ s₁ 0 0 y) {x : X.Srf.S} (hx : x ∉ (endSystem δ X.hB).pts) :
    sev (isMatched_mapBundle 𝒜 h.free) (le_rfl.trans (Nat.le_succ 2)) 0 x (α ((twoSec s₂ s₁ 0 0 y).1.2, (twoSec s₂ s₁ 0 0 y).1.1)) + b₀ x (twoSec s₂ s₁ 0 0 y).2 = dTot C (kcen X 𝒜 h) x (((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)).symm (0, y)) := by
  refine forall_floorPart (P := fun x => x ∉ (endSystem δ X.hB).pts → sev (isMatched_mapBundle 𝒜 h.free) (le_rfl.trans (Nat.le_succ 2)) 0 x (α ((twoSec s₂ s₁ 0 0 y).1.2, (twoSec s₂ s₁ 0 0 y).1.1)) + b₀ x (twoSec s₂ s₁ 0 0 y).2 =
      dTot C (kcen X 𝒜 h) x (((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)).symm (0, y))) (fun i z hx => ?_) x hx
  have hz : z ∉ (X.floorPart.sys i).pts := fun h1 => hx ((pts_restr (X.floorPart.sat i)).1 h1)
  refine Eq.trans ?_ ((hRep i (twoPart (twoSec s₂ s₁ 0 0 y) i) z hz).symm.trans (dTot_common s₂ s₁ hs₂ hs₁ hNp hNd hy i hz).symm)
  refine congrArg₂ (· + ·) (hα (fun i => (twoPart (twoSec s₂ s₁ 0 0 y) i).1) i z) ?_
  cases i <;> rfl

include hs₂ hs₁ hNp hNd hRep hα in
/-- **The conditions of the common elements** are the sums of the values of the directions at the building. -/
theorem centreStab_common {ι : Type} [Fintype ι] {𝒮 : Stab (K × FreeSec 𝒜 h) (((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) A₀ B₀} {x : ι → X.Srf.S} {f : ι → ℝ × (Fin X.N → ℝ) →L[ℝ] B₀}
    (hx : ∀ j, x j ∉ (endSystem δ X.hB).pts) (hπ : ∀ k ξ, 𝒮.π (k, ξ) = ∑ j, f j (sev (isMatched_mapBundle 𝒜 h.free) (le_rfl.trans (Nat.le_succ 2)) 0 (x j) ξ + b₀ (x j) k)) {y : PartKer D₀ 𝒱 true c₂ × PartKer D₀ 𝒱 false c₁} (hy : IsCommon s₂ s₁ 0 0 y) :
    (centreStab α 𝒮).π (twoSec s₂ s₁ 0 0 y) = ∑ j, f j (dTot C (kcen X 𝒜 h) (x j) (((unip N hN).trans (twoFloorsE ho p hs c c₂ c₁ hD ht)).symm (0, y))) :=
  centreStab_of_values hπ (twoSec s₂ s₁ 0 0 y) fun j => value_common s₂ s₁ hs₂ hs₁ hNp hNd hRep hα hy (hx j)

end Common

end ChartData
end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["subsingleton_nodVal", "FreeSec", "centreForm", "centreStab", "valE_symm_centreStab", "centreStab_π", "centreStab_of_values", "forall_floorPart", "exists_centreSec", "value_common", "centreStab_common"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
