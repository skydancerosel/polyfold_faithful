import SFT.Orientation.NeckFreeFloors
import SFT.Orientation.NeckChartStack
import SFT.Orientation.NeckFloorExact
import SFT.Orientation.ChartFloorForm

/-!
# The stabilization of the centre of a chart in the coordinates of its two floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Over a chart without nodes in a floor, the end system in which all points with weights are punctures is the end system of the building (`endSystem_free_eq`). The orientations of the glued maps are read on the two floors of the first, the splittings at the building use the floors of the second, with the coordinates `α` of the sections and `twoPartsForm` of the forms.

* `exists_partCols`: the columns of the constants at the interface on the two floors.
* **`exists_read_centre`**: both forms of a stabilization of the centre are good at the matched operators of the floors, and they read the same orientations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT.ChartData

open BuildingDisks NodedSurface EndSystem EndBundle Building Filler SFT.Orientation BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}
  {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] [Fintype (endSystem δ X.hB).Γ] [∀ i, Fintype (X.floorPart.sys i).Γ]

/-- The columns of the constants on the two floors exist. -/
theorem exists_partCols (c₀ : K →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) : ∃ c : ∀ i, K →L[ℝ] PartForm 𝒜 h i,
    ∀ i k z, (mapBundle 𝒜 (X.floorPart.restr_map h i)).ev le_rfl 0 z (c i k) = (mapBundle 𝒜 h.free).ev le_rfl 0 (X.floorPart.val i z) (c₀ k) := by
  let L : K →L[ℝ] (PartForm 𝒜 h true × PartForm 𝒜 h false) := (((frI 𝒜 h).trans (twoPartsForm (𝒜 := 𝒜) (h := h)) : (((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) ≃L[ℝ] _) : (((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) →L[ℝ] _) ∘L c₀
  refine ⟨fun i => match i with
    | true => .fst ℝ _ _ ∘L L
    | false => .snd ℝ _ _ ∘L L, fun i k z => ?_⟩
  have h1 := (isSplit_map 𝒜 h X.floorPart).formS_apply (le_refl 2) (boolE (fun i => PartForm 𝒜 h i) (L k)) i z
  have h2 : (isSplit_map 𝒜 h X.floorPart).formS (le_refl 2) 0 (boolE (fun i => PartForm 𝒜 h i) (L k)) = frI 𝒜 h (c₀ k) := ((isSplit_map 𝒜 h X.floorPart).formU (le_refl 2) 0).apply_symm_apply _
  rw [h2] at h1
  refine Eq.trans ?_ (h1.symm.trans (evM_frI _ _))
  cases i <;> rfl

variable [DecidableEq (endSystem δ X.hB).free.Γ] [Fintype (endSystem δ X.hB).free.Γ]

set_option maxHeartbeats 3200000 in
-- the statement contains the spaces of sections and forms of both systems with all their instances
/-- **The stabilization of the centre in the coordinates of the floors.** `α` joins the sections on the floors to one section, `c i` are the columns `c₀` on the floors. If `𝒮` is good at the centre, then its two forms, over `floorPart.free` and over `floorPart`, are good at the matched operators, and they read the same orientations. -/
theorem exists_read_centre [IsEmpty (FloorNode X.B)] {d : WeightSelector J} {𝔉 : OrbitFrames d (2 + 0)} {𝒪 : OrbitData (endSystem δ X.hB).free J X.B.a X.B.u} (hU : 𝒪.Uses 𝔉 0)
    [∀ i, DecidableEq (X.floorPart.free.sys i).Γ] [∀ i, Fintype (X.floorPart.free.sys i).Γ] [∀ i, DecidableEq (X.floorPart.sys i).Γ]
    {lw : ∀ i, List (X.floorPart.free.sys i).Γ} (hn : ∀ i, (lw i).Nodup) (hn' : ∀ i y, y ∈ lw i) {lb : ∀ i, List (X.floorPart.sys i).Γ} (hm : ∀ i, (lb i).Nodup) (hm' : ∀ i y, y ∈ lb i) (hlb : ∀ i, (lb i).map (fun y => X.floorPart.val i y.1) = (lw i).map fun y => X.floorPart.val i y.1)
    {c₀ : K →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0} {c : ∀ i, K →L[ℝ] PartForm 𝒜 h i} (hc : ∀ i k z, (mapBundle 𝒜 (X.floorPart.restr_map h i)).ev le_rfl 0 z (c i k) = (mapBundle 𝒜 h.free).ev le_rfl 0 (X.floorPart.val i z) (c₀ k))
    {A₀ B₀ : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
    {𝒮 : Stab (K × (sec (isMatched_mapBundle 𝒜 h.free) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0) (((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) A₀ B₀} (h𝒮 : 𝒮.Good (colsOp c₀ (floorSec 𝒜 h.free 𝒪.hasOrbitEnds (le_refl 2) 0)))
    {α : (PartSec 𝒜 h true × PartSec 𝒜 h false) ≃L[ℝ] (sec (isMatched_mapBundle 𝒜 h.free) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0}
    (hα : ∀ (w : ∀ i, PartSec 𝒜 h i) i z, sev (isMatched_mapBundle 𝒜 h.free) (le_rfl.trans (Nat.le_succ 2)) 0 (X.floorPart.val i z) (α (w true, w false)) = sev (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (Nat.le_succ 2) 0 z (w i)) :
    ∃ (c₂ : K →L[ℝ] FormPart 𝒜 (le_refl 2) h.free X.floorPart.free 0 true) (c₁ : K →L[ℝ] FormPart 𝒜 (le_refl 2) h.free X.floorPart.free 0 false) (_ : ∀ k, c₀ k = (isSplit_map 𝒜 h.free X.floorPart.free).formU (le_refl 2) 0 (c₂ k, c₁ k))
      (h𝒮' : (𝒮.pull (stackExtE K ((isSplit_map 𝒜 h.free X.floorPart.free).secU (isMatched_mapBundle 𝒜 h.free) (fun _ => isMatched_mapBundle 𝒜 _) (le_rfl.trans (Nat.le_succ 2)) 0)) ((ContinuousLinearEquiv.prodComm ℝ _ _).trans ((isSplit_map 𝒜 h.free X.floorPart.free).formU (le_refl 2) 0))).Good
        (matchOp (rowOp c₁ (floorSec 𝒜 _ (X.floorPart.free.orbits 𝒪 false).hasOrbitEnds (le_refl 2) 0)) (rowOp c₂ (floorSec 𝒜 _ (X.floorPart.free.orbits 𝒪 true).hasOrbitEnds (le_refl 2) 0))))
      (hS : (𝒮.pull (stackExtE K α) ((ContinuousLinearEquiv.prodComm ℝ _ _).trans ((twoPartsForm (𝒜 := 𝒜) (h := h)).symm.trans (frI 𝒜 h).symm))).Good
        (matchOp (rowOp (c false) (floorSec 𝒜 (X.floorPart.restr_map h false) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) false).hasOrbitEnds (le_refl 2) 0)) (rowOp (c true) (floorSec 𝒜 (X.floorPart.restr_map h true) (X.floorPart.orbits (𝒪.ofEq (endSystem_free_eq X)) true).hasOrbitEnds (le_refl 2) 0)))),
      ∀ κ : Or (zK K), Stab.read hS (stackMatchOr κ (extOr (isExt_rowOp (c true) _) (mapOr 𝒜 _ (le_refl 2) ((OrbitData.ofEq_uses (endSystem_free_eq X) hU).part true) (hm true) (hm' true)) κ) (extOr (isExt_rowOp (c false) _) (mapOr 𝒜 _ (le_refl 2) ((OrbitData.ofEq_uses (endSystem_free_eq X) hU).part false) (hm false) (hm' false)) κ)) =
        Stab.read h𝒮' (stackMatchOr κ (extOr (isExt_rowOp c₂ _) (mapOr 𝒜 _ (le_refl 2) (hU.part true) (hn true) (hn' true)) κ) (extOr (isExt_rowOp c₁ _) (mapOr 𝒜 _ (le_refl 2) (hU.part false) (hn false) (hn' false)) κ)) := by
  obtain ⟨s, f, hs, hf, G⟩ := exists_floors_of_eq (m := 0) 𝒜 (le_refl 2) (endSystem_free_eq X) (h := h) (h' := h.free) (𝒰 := X.floorPart) (𝒰' := X.floorPart.free) rfl (𝒪.ofEq_heq (endSystem_free_eq X)) (OrbitData.ofEq_uses (endSystem_free_eq X) hU) hU hm hm' hn hn' hlb K
  let σ := isSplit_map 𝒜 h.free X.floorPart.free
  let c' : ∀ i, K →L[ℝ] FormPart 𝒜 (le_refl 2) h.free X.floorPart.free 0 i := fun i => ((f i).symm : PartForm 𝒜 h i →L[ℝ] _) ∘L c i
  have hcc : ∀ i k, c i k = f i (c' i k) := fun i k => ((f i).apply_symm_apply _).symm
  have h0 : ∀ k, c₀ k = σ.formU (le_refl 2) 0 (c' true k, c' false k) := fun k => (mapBundle 𝒜 h.free).ev_inj fun y => by
    obtain ⟨i, z, rfl⟩ := X.floorPart.free.exists_val y
    refine ((hc i k z).symm.trans ?_).trans (σ.formS_apply (le_refl 2) _ i z).symm
    rw [hcc, hf i _ z z rfl]
    cases i <;> rfl
  have h1 := good_pull_stack (NeckSurf.floorSec_split 𝒜 h.free 0 𝒪 (le_refl 2) X.floorPart.free) h0 h𝒮
  obtain ⟨𝒯, hT, p1, p2, p3⟩ := G hcc h1
  have hw : ∀ i (v : PartSec 𝒜 h i), s i ((s i).symm v) = v := fun i v => (s i).apply_symm_apply v
  have e : 𝒯 = 𝒮.pull (stackExtE K α) ((ContinuousLinearEquiv.prodComm ℝ _ _).trans ((twoPartsForm (𝒜 := 𝒜) (h := h)).symm.trans (frI 𝒜 h).symm)) := by
    have e1 : 𝒯.c = (𝒮.pull (stackExtE K α) ((ContinuousLinearEquiv.prodComm ℝ _ _).trans ((twoPartsForm (𝒜 := 𝒜) (h := h)).symm.trans (frI 𝒜 h).symm))).c := ContinuousLinearMap.ext fun x => by
      have q := (p2 x).symm
      let η := (𝒮.c x)
      have b : ∀ i z, (mapBundle 𝒜 (X.floorPart.restr_map h i)).ev le_rfl 0 z (boolE (fun i => PartForm 𝒜 h i) (twoPartsForm (𝒜 := 𝒜) (h := h) (frI 𝒜 h η)) i) = (mapBundle 𝒜 h.free).ev le_rfl 0 (X.floorPart.val i z) η := fun i z => by
        have h1 := (isSplit_map 𝒜 h X.floorPart).formS_apply (le_refl 2) (boolE (fun i => PartForm 𝒜 h i) (twoPartsForm (𝒜 := 𝒜) (h := h) (frI 𝒜 h η))) i z
        have h2 : (isSplit_map 𝒜 h X.floorPart).formS (le_refl 2) 0 (boolE (fun i => PartForm 𝒜 h i) (twoPartsForm (𝒜 := 𝒜) (h := h) (frI 𝒜 h η))) = frI 𝒜 h η := ((isSplit_map 𝒜 h X.floorPart).formU (le_refl 2) 0).apply_symm_apply _
        rw [h2] at h1
        exact h1.symm.trans (evM_frI _ _)
      have b' : ∀ i z, (mapBundle 𝒜 (h.free.restr (X.floorPart.free.sat i) (hU := X.floorPart.free.closed i))).ev le_rfl 0 z (boolE (fun i => FormPart 𝒜 (le_refl 2) h.free X.floorPart.free 0 i) ((σ.formU (le_refl 2) 0).symm η) i) = (mapBundle 𝒜 h.free).ev le_rfl 0 (X.floorPart.val i z) η := fun i z => by
        have h1 := σ.formS_apply (le_refl 2) (boolE (fun i => FormPart 𝒜 (le_refl 2) h.free X.floorPart.free 0 i) ((σ.formU (le_refl 2) 0).symm η)) i z
        have h2 : σ.formS (le_refl 2) 0 (boolE (fun i => FormPart 𝒜 (le_refl 2) h.free X.floorPart.free 0 i) ((σ.formU (le_refl 2) 0).symm η)) = η := (σ.formU (le_refl 2) 0).apply_symm_apply _
        rw [h2] at h1
        exact h1.symm
      have g : ∀ i, f i (boolE (fun i => FormPart 𝒜 (le_refl 2) h.free X.floorPart.free 0 i) ((σ.formU (le_refl 2) 0).symm η) i) = boolE (fun i => PartForm 𝒜 h i) (twoPartsForm (𝒜 := 𝒜) (h := h) (frI 𝒜 h η)) i := fun i =>
        (mapBundle 𝒜 (X.floorPart.restr_map h i)).ev_inj fun z => (hf i _ z z rfl).trans ((b' i z).trans (b i z).symm)
      exact q.symm.trans (Prod.ext (g false) (g true))
    have e2 : 𝒯.π = (𝒮.pull (stackExtE K α) ((ContinuousLinearEquiv.prodComm ℝ _ _).trans ((twoPartsForm (𝒜 := 𝒜) (h := h)).symm.trans (frI 𝒜 h).symm))).π := ContinuousLinearMap.ext fun ⟨⟨v₁, v₂⟩, k⟩ => by
      have q : 𝒯.π ((v₁, v₂), k) = 𝒯.π ((s false ((s false).symm v₁), s true ((s true).symm v₂)), k) := by rw [hw, hw]
      refine q.trans ((p1 _ _ k).trans ?_)
      change 𝒮.π (k, σ.secU (isMatched_mapBundle 𝒜 h.free) (fun _ => isMatched_mapBundle 𝒜 _) (le_rfl.trans (Nat.le_succ 2)) 0 ((s true).symm v₂, (s false).symm v₁)) = 𝒮.π (k, α (v₂, v₁))
      refine congrArg (fun v => 𝒮.π (k, v)) (sev_inj (isMatched_mapBundle 𝒜 h.free) fun y => ?_)
      obtain ⟨i, z, rfl⟩ := X.floorPart.free.exists_val y
      let w : ∀ i, PartSec 𝒜 h i := fun i => boolE (fun i => PartSec 𝒜 h i) (v₂, v₁) i
      refine (σ.secS_apply (isMatched_mapBundle 𝒜 h.free) (fun _ => isMatched_mapBundle 𝒜 _) (le_rfl.trans (Nat.le_succ 2)) _ i z).trans (Eq.trans ?_ (hα w i z).symm)
      have t : ∀ v : PartSec 𝒜 h i, sev (isMatched_mapBundle 𝒜 (h.free.restr (X.floorPart.free.sat i) (hU := X.floorPart.free.closed i))) (le_rfl.trans (Nat.le_succ 2)) 0 z ((s i).symm v) = sev (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (Nat.le_succ 2) 0 z v := fun v => by
        refine (hs i ((s i).symm v) z z rfl).symm.trans ?_
        rw [hw]
      refine Eq.trans ?_ (t (w i))
      cases i <;> rfl
    cases 𝒯
    exact congrArg₂ Stab.mk e1 e2
  subst e
  exact ⟨c' true, c' false, h0, h1, hT, p3⟩

end SFT.ChartData
