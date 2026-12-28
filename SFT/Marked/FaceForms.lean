import SFT.Marked.FormSplit
import SFT.Marked.CutInjective
import SFT.Marked.EvaluationForms
import SFT.Marked.JoinLimit

/-!
# The forms `Ω_w` on the faces with two floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2.

* `markMultiset_floors`: the values at the marked points of a connected building with two floors are those of its two floors.
* `CutsOn.markValues_eq`: so they are the values at the images under the two cut maps, at the solutions of the face near `x`.
* **`CutsOn.evalForm_eq`**: on the tangent space of a submanifold of the solutions of the face, `Ω_w = ∑_S ± cut_u^*Ω_{w''} ∧ cut_v^*Ω_{w'}`, where `S` is the set of the letters on the lower floor `v`, `w' = w|S` and `w'' = w|Sᶜ`.
* `CutsOn.evalForm_eq_degrees`: only the sets `S` with the degrees `deg w'' = p`, `deg w' = q` occur, if `p`, `q` are the dimensions of the solutions of the two floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation Polyfold.MPolyfold

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}

/-- **The marked points of a building with two floors lie on its floors.** The building need not be connected. -/
theorem Building.markMultiset_floors {α : Building H 3 (δ.δ 0).δ} (ht : α.data.top = 1) : α.markMultiset = (α.floorBlock ht.ge).markMultiset + (α.floorBlock (Nat.zero_le _)).markMultiset := by
  have hr : ∀ {i : ℕ} (hi : i ≤ α.data.top), range (partIncl (α.isPart_floorPart hi)) = α.floorPart i := fun hi => α.dom.range_incl (α.isPart_floorPart hi).clopen
  refine markMultiset_of_parts (i := partIncl (α.isPart_floorPart ht.ge)) (j := partIncl (α.isPart_floorPart (Nat.zero_le _))) (agree_part _).emb.emb.injective (agree_part _).emb.emb.injective (fun x y h1 => ?_) (fun z hz => ?_) (agree_part _).mark (agree_part _).mark (fun _ => rfl) fun _ => rfl
  · have h2 : partIncl (α.isPart_floorPart ht.ge) x ∈ α.floorPart 1 := (hr ht.ge).subset (mem_range_self x)
    have h3 : partIncl (α.isPart_floorPart (Nat.zero_le _)) y ∈ α.floorPart 0 := (hr (Nat.zero_le _)).subset (mem_range_self y)
    rw [h1] at h2
    exact zero_ne_one (h3.1.symm.trans h2.1)
  · have h1 : ¬ α.data.IsTrivialCyl z := fun h2 => notMem_mark_of_isTrivialCyl h2 hz
    have h2 := α.isBuilding.floor_le z
    rcases (show α.data.floor z = 1 ∨ α.data.floor z = 0 by omega) with h3 | h3
    · exact Or.inl ((hr ht.ge).symm.subset ⟨h3, h1⟩)
    · exact Or.inr ((hr (Nat.zero_le _)).symm.subset ⟨h3, h1⟩)

variable [HasProperEmbedding E Q] {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}
  {ι : Type} [Fintype ι] {α : Building H 3 (δ.δ 0).δ} {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {xb : 𝒥 → R.S.A.X.PObj.Level 1}
  {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} {S : ScOperator 𝔤.c.φ.model.E 𝔤.V} {e : 𝒥 ≃ Fin (α.data.top + 1)} {O : Set R.S.A.Obj} {bv bu : 𝒥}

/-- The values at the marked points at a solution `y` of the face are those at `cut_u(y)` and those at `cut_v(y)`. -/
theorem CutsOn.markValues_eq (hO : CutsOn 𝔤 S α e O) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (ht : α.data.top = 1) (hbv : (e bv).1 = 0) (hbu : (e bu).1 = 1)
    {y : R.S.A.Obj} (hy : y ∈ O) (hd : R.S.A.X.PObj.degIndex y = 1) {γ : Building H 3 (δ.δ 0).δ} (hγ : R.g y = buildingClass δ γ) :
    markValues R y = markValues R (𝔤.cut S bu y) + markValues R (𝔤.cut S bv y) := by
  have hd' : R.S.A.X.PObj.degIndex y = R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) := hd.trans ((degIndex_eq_top hx).trans ht).symm
  have hγt : γ.data.top = 1 := (hO.top_eq y hy hd' γ hγ).trans ht
  have h1 : ∀ (b : 𝒥) (i : ℕ) (hi : (e b).1 = i) (hi' : i ≤ γ.data.top), markValues R (𝔤.cut S b y) = (γ.floorBlock hi').markMultiset.map ULift.up := by
    rintro b _ rfl hi'
    exact _root_.SFT.markValues_eq R (hO.floor y hy hd' γ hγ b hi')
  rw [h1 bu 1 hbu hγt.ge, h1 bv 0 hbv (Nat.zero_le _), _root_.SFT.markValues_eq R hγ, Building.markMultiset_floors hγt, Multiset.map_add]

variable {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i))

/-- **The form `Ω_w` on a face.** Let `N` be a submanifold of solutions of the face near `x` over arbitrary buildings, which need not be connected. On its tangent spaces `Ω_w` is the sum over the sets `S` of places of `(-1)^{ε(S)} cut_u^*Ω_{w|Sᶜ} ∧ cut_v^*Ω_{w|S}`. -/
theorem CutsOn.evalForm_eq (hO : CutsOn 𝔤 S α e O) (hS : 𝔤.IsCut S) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (ht : α.data.top = 1) (hbv : (e bv).1 = 0) (hbu : (e bu).1 = 1)
    {N : Set R.S.A.Obj} {k : ℕ} (hN : R.S.A.X.PObj.IsSubmanifoldOfDim N k) (hd : ∀ y ∈ N, y ∈ O → R.S.A.X.PObj.degIndex y = 1)
    (w : List τ) (y : R.S.A.X.PObj.Level 1) (hy : R.S.A.X.PObj.levelVal 1 y ∈ N) (hyO : R.S.A.X.PObj.levelVal 1 y ∈ O) (hred : ∀ β ∈ R.S.A.X.PObj.submanifoldTangent N (R.S.A.X.PObj.levelVal 1 y), R.S.A.X.PObj.IsReducedVec (R.S.A.X.PObj.levelVal 1 y) β)
    (β : Fin (wordDeg d w) → R.S.A.X.PObj.tangentFiber y) (hβ : ∀ i, (β i).1 ∈ R.S.A.X.PObj.submanifoldTangent N (R.S.A.X.PObj.levelVal 1 y)) :
    evalForm R Θ w y β = ∑ I : Finset (Fin w.length), (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour I) *
      ((altWedge (pullOn (hS.isScSmoothOn_cut bu) (evalForm R Θ (Weyl.restrictWord w Iᶜ)) y (hO.subset hyO)) (pullOn (hS.isScSmoothOn_cut bv) (evalForm R Θ (Weyl.restrictWord w I)) y (hO.subset hyO))).domDomCongr
        (finCongr (wordDeg_restrictWord_add d w I))) β := by
  have h1 : ∀ z ∈ (N ∩ O) ∩ 𝔤.cutDom S, markValues R z = markValues R (𝔤.cut S bu z) + markValues R (𝔤.cut S bv z) := fun z hz => by
    obtain ⟨T⟩ := ChartTriv.nonempty R z
    exact hO.markValues_eq hx ht hbv hbu hz.1.2 (hd z hz.1.1 hz.1.2) (buildingClass_bld T T.mem).symm
  have hT := submanifoldTangent_inter_isOpen (P := R.S.A.X.PObj) (A := N) hO.isOpen hyO
  exact wordForm_split_finset (N := N ∩ O) (isFiniteValued_markValues R) (isFiniteValued_markValues R) (isFiniteValued_markValues R) (hS.isScSmoothOn_cut bu) (hS.isScSmoothOn_cut bv) h1
    (fun i => formFamily Homeomorph.ulift.{1} (Θ i)) w y (hO.subset hyO) (hN.inter_isOpen hO.isOpen) ⟨hy, hyO⟩ (hT ▸ hred) β (hT ▸ hβ)

open Classical in
/-- **The form `Ω_w` on a face, with the terms of the right degrees only.** If the derivatives of `cut_u`, `cut_v` carry the vectors `β` into spaces of the dimensions `p` and `q` with `p + q = deg w`, then only the sets `I` with `deg (w|Iᶜ) = p` and `deg (w|I) = q` occur. -/
theorem CutsOn.evalForm_eq_degrees (hO : CutsOn 𝔤 S α e O) (hS : 𝔤.IsCut S) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (ht : α.data.top = 1) (hbv : (e bv).1 = 0) (hbu : (e bu).1 = 1)
    {N : Set R.S.A.Obj} {k : ℕ} (hN : R.S.A.X.PObj.IsSubmanifoldOfDim N k) (hd : ∀ y ∈ N, y ∈ O → R.S.A.X.PObj.degIndex y = 1)
    (w : List τ) (y : R.S.A.X.PObj.Level 1) (hy : R.S.A.X.PObj.levelVal 1 y ∈ N) (hyO : R.S.A.X.PObj.levelVal 1 y ∈ O) (hred : ∀ β ∈ R.S.A.X.PObj.submanifoldTangent N (R.S.A.X.PObj.levelVal 1 y), R.S.A.X.PObj.IsReducedVec (R.S.A.X.PObj.levelVal 1 y) β)
    (β : Fin (wordDeg d w) → R.S.A.X.PObj.tangentFiber y) (hβ : ∀ i, (β i).1 ∈ R.S.A.X.PObj.submanifoldTangent N (R.S.A.X.PObj.levelVal 1 y)) {p q : ℕ} (hpq : p + q = wordDeg d w)
    {yu yv : R.S.A.X.PObj.Level 1} (hyu : 𝔤.cut S bu (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 yu) (hyv : 𝔤.cut S bv (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 yv)
    (Eu : Submodule ℝ (R.S.A.X.PObj.tangentFiber yu)) (Ev : Submodule ℝ (R.S.A.X.PObj.tangentFiber yv)) [FiniteDimensional ℝ Eu] [FiniteDimensional ℝ Ev] (hEu : Module.finrank ℝ Eu = p) (hEv : Module.finrank ℝ Ev = q)
    (hβu : ∀ i, tangentMapOnCLM (hS.isScSmoothOn_cut bu) (hO.subset hyO) hyu (β i) ∈ Eu) (hβv : ∀ i, tangentMapOnCLM (hS.isScSmoothOn_cut bv) (hO.subset hyO) hyv (β i) ∈ Ev) :
    evalForm R Θ w y β = ∑ I : Finset (Fin w.length) with wordDeg d (Weyl.restrictWord w Iᶜ) = p ∧ wordDeg d (Weyl.restrictWord w I) = q, (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour I) *
      ((altWedge (pullOn (hS.isScSmoothOn_cut bu) (evalForm R Θ (Weyl.restrictWord w Iᶜ)) y (hO.subset hyO)) (pullOn (hS.isScSmoothOn_cut bv) (evalForm R Θ (Weyl.restrictWord w I)) y (hO.subset hyO))).domDomCongr
        (finCongr (wordDeg_restrictWord_add d w I))) β := by
  rw [hO.evalForm_eq Θ hS hx ht hbv hbu hN hd w y hy hyO hred β hβ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun I _ => ?_
  split_ifs with hI
  · rfl
  · have h1 := wordDeg_restrictWord_add d w I
    obtain rfl : yu = _ := R.S.A.X.PObj.levelVal_injective 1 (hyu.symm.trans (R.S.A.X.PObj.levelVal_levelMk 1 _ ((hS.isScSmoothOn_cut bu).mapsTo_levelSet 1 ⟨hO.subset hyO, R.S.A.X.PObj.levelVal_mem y⟩)).symm)
    obtain rfl : yv = _ := R.S.A.X.PObj.levelVal_injective 1 (hyv.symm.trans (R.S.A.X.PObj.levelVal_levelMk 1 _ ((hS.isScSmoothOn_cut bv).mapsTo_levelSet 1 ⟨hO.subset hyO, R.S.A.X.PObj.levelVal_mem y⟩)).symm)
    exact mul_eq_zero_of_right _ (altWedge_eq_zero_of_finrank _ _ _ _ Eu Ev hEu hEv h1 hpq (fun h2 => hI ⟨h2, by omega⟩) β hβu hβv)

end SFT
