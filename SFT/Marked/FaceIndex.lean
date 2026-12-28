import SFT.Marked.FloorNumbers
import SFT.Marked.LocalCount

/-!
# Dimensions and marked points near a face

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1, 15.4 and 18.4.

* `localValue_evalEp_eq_zero`: the local values of `Ω_w` are `0` at the solutions whose number of marked points is not the number of letters of `w`.
* `ConsistentPerturbation.hasInd_join`: the dimension at a joined solution is one more than the sum of the dimensions at the floors.
* `ConsistentPerturbation.exists_bdPart_eq_empty`: near a solution of another dimension the boundary of the part of dimension `m + 1` is empty.
* `ConsistentPerturbation.exists_floorData`: an object, a chart and an isomorphism at a solution.
-/

universe u

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

/-- A form which is `0` at the points over `W` has the value `0` on the tangent vectors at these points. -/
theorem Polyfold.EpGroupoid.epFormEval_eq_zero {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor} {m : ℕ} {W : Set Obj} (η : X.epForms m)
    (hz : ∀ y : X.PObj.Level 1, X.PObj.levelVal 1 y ∈ W → η.1 y = 0) (α : Fin m → X.PObj.TangentSpace) (hα : ∀ j, X.PObj.levelVal 1 (X.PObj.tangentProj (α j)) ∈ W) : (X.epFormEval m).ev η α = 0 := by
  change MPolyfold.evalFamily η.1 α = 0
  unfold MPolyfold.evalFamily
  split_ifs with h1 h2
  · rw [hz _ (hα _)]; rfl
  · rfl
  · rfl

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  {τ : Type*} {d : τ → ℕ} {Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)} {hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)}

/-! ## 1. The number of the marked points -/

set_option maxHeartbeats 3200000 in
/-- **The local value of `Ω_w` is `0` if the number of the marked points is not the number of the letters.** -/
theorem localValue_evalEp_eq_zero {α : Building H 3 (δ.δ 0).δ} {x : R.S.A.X.PObj.Level 1} (o : PtOrientation R hn hR) (V : Set R.S.A.Obj) (w : List τ) (hw : α.cls.1.2.1 ≠ w.length) (K : Set (BldSpace δ)) :
    localValue 𝒰 Λ α.cls o V x (ConsistentPerturbation.evalEp (R := R) Θ hΘ w) K = 0 := by
  have hz : ∀ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y ∈ indexClassPart R 𝒰 α.cls (wordDeg d w) → evalForm R Θ w y = 0 := fun y hy => by
    obtain ⟨T⟩ := ChartTriv.nonempty R (R.S.A.X.PObj.levelVal 1 y)
    have h1 := class_bld T
    have h2 : (T.bld (R.S.A.X.PObj.levelVal 1 y)).cls = α.cls := by
      have h3 : R.g (R.S.A.X.PObj.levelVal 1 y) ∈ classSet δ α.cls := hy.1.2
      rw [h1] at h3
      exact mem_classSet_iff.1 h3
    refine evalForm_eq_zero_of_card (α := T.bld (R.S.A.X.PObj.levelVal 1 y)) R Θ w y h1 fun h3 => hw ?_
    rw [h3, ← h2]; rfl
  classical
  unfold localValue
  split_ifs with h1 h2 h3 h4
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [FormEval.msInteg_eq_zero_of_ev_eq_zero, mul_zero]
    intro y hy N' hN' hyN α' hα'
    have hyi : y ∈ indexClassPart R 𝒰 α.cls (wordDeg d w) := by
      have h5 := (LocalBranchingStructure.mem_supp_iff h3.choose.toLocalBranchingStructure (h3.choose.subset_U i hy.2)).2 ⟨i, hy.2⟩
      rw [supp_indicator] at h5
      exact h5.1
    have h6 : ∀ j, R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.tangentProj (α' j)) = y := fun j => (hα' j).1
    exact (R.S.A.baseEP.epFormsInftyEval_of_zero _ _ hN' hyN hα').trans (epFormEval_eq_zero _ hz _ fun j => (h6 j).symm ▸ hyi)
  · rfl
  · rw [ptValue]
    change _ * (evalForm R Θ w x) _ = 0
    rw [hz x h1]
    exact mul_zero _
  · rfl
  · rfl

/-! ## 2. The index -/

namespace ConsistentPerturbation

variable (h : ConsistentPerturbation R 𝒰 Λ) {v u : Building H 3 (δ.δ 0).δ}

include h in
/-- **The dimension at a joined solution** is one more than the sum of the dimensions at the floors. -/
theorem hasInd_join (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hv : v.data.top = 0) (hu : u.data.top = 0) (cv : v.cls.IsConn) (cu : u.cls.IsConn) (sv : IsSolutionFor 𝒰 Λ v) (su : IsSolutionFor 𝒰 Λ u) (M : PMatching v u) {p q : ℕ} (hiu : HasInd R u ((p : ℤ) + 1)) (hiv : HasInd R v ((q : ℤ) + 1)) :
    HasInd R (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (((p + q + 1 : ℕ) : ℤ) + 1) := by
  have nv := not_isTrivialCyl_of_conn hv cv
  have nu := not_isTrivialCyl_of_conn hu cu
  have hα := (h.isSolutionFor_join hv hu nv nu sv su M).1
  obtain ⟨i, hi, -⟩ := h.existsUnique_ind hR (isTameFredholm_rep hn hR).1 hα
  have h1 := hasInd_floors hn hR (h.isSolutionFor_iff_floors.1 hα).1 hi (j := fun m : Fin (1 + 1) => if m.1 = 0 then (q : ℤ) + 1 else (p : ℤ) + 1) (fun m => by
    have hm2 : m.1 = 0 ∨ m.1 = 1 := by have h0 : m.1 < 1 + 1 := m.2; omega
    obtain ⟨m, hm'⟩ := m
    obtain rfl | rfl := hm2
    · exact hiv.congr ⟨(floorBlock_join_low hv hu M nv).some.symm⟩
    · exact hiu.congr ⟨(floorBlock_join_upp hv hu M nu).some.symm⟩)
  have h2 : (((p + q + 1 : ℕ) : ℤ) + 1) = i := by
    rw [h1]
    refine Eq.trans ?_ (Fin.sum_univ_two (fun m : Fin (1 + 1) => if m.1 = 0 then (q : ℤ) + 1 else (p : ℤ) + 1)).symm
    simp only [Fin.val_zero, Fin.val_one, if_true, one_ne_zero, if_false]
    push_cast; ring
  rw [h2]; exact hi

include h in
/-- The dimension at a solution, as a natural number. -/
theorem exists_dim (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) : ∃ p : ℕ, HasInd R α ((p : ℤ) + 1) := by
  obtain ⟨i, hi, -⟩ := h.existsUnique_ind hR (isTameFredholm_rep hn hR).1 hα
  have h1 := h.one_le_ind hR (isTameFredholm_rep hn hR).1 hα hi
  exact ⟨(i - 1).toNat, by rwa [Int.toNat_of_nonneg (by omega), sub_add_cancel]⟩

include h in
theorem dim_eq_of_mem (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {p m : ℕ} (hi : HasInd R α ((p : ℤ) + 1)) {x : R.S.A.Obj} (hx : R.g x = buildingClass δ α) (hxi : x ∈ indexClassPart R 𝒰 α.cls m) : m = p := by
  have hF := (isTameFredholm_rep hn hR).1
  have h1 : (0 : ℚ) < (pullΛ R Λ (R.F x) : ℚ) := h.modelTheta_pos hn hR hα hx
  have h2 : HasInd R α ((m : ℤ) + 1) := ⟨x, hx, by
    rw [add_sub_cancel_right]
    exact h.isIndexAt_of_mem hF (isTameFredholm_rep hn hR).2 hxi (by exact_mod_cast h1)⟩
  have h3 := (h.existsUnique_ind hR hF hα).unique h2 hi
  omega

include h in
/-- If the dimension at a solution is not `m`, the buildings near it are not limits of solutions of dimension `m` in the same class. -/
theorem exists_bdPart_eq_empty (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {p m : ℕ} (hi : HasInd R α ((p : ℤ) + 1)) (hp : m + 1 ≠ p) :
    ∃ W₁ : Set (BldSpace δ), IsOpen W₁ ∧ buildingClass δ α ∈ W₁ ∧ ∀ Z ⊆ W₁, bdPart R 𝒰 Λ α.cls m Z = ∅ := by
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
  have hxi : x ∉ indexClassPart R 𝒰 α.cls (m + 1 : ℕ) := fun h1 => hp (h.dim_eq_of_mem hn hR hα hi hx h1)
  have hO := h.isOpen_classPart_diff (a := α.cls) (isTameFredholm_rep hn hR).2 (m + 1 : ℕ)
  have h1 := image_g_mem_nhds hO ⟨mem_classPart_of_solution hα hx, hxi⟩ hx
  obtain ⟨W₁, w1, w2, w3⟩ := mem_nhds_iff.1 h1
  refine ⟨W₁, w2, w3, fun Z hZ => eq_empty_of_forall_notMem fun q hq => ?_⟩
  obtain ⟨y, hy, hqy⟩ := q.2
  have h2 := (supp_boundaryTheta_subset _ hy).2
  rw [supp_indicator] at h2
  obtain ⟨z, hz, hzy⟩ := w1 (hZ hq)
  have h3 : R.g y = R.g z := by
    rw [hzy, ← hqy]
  obtain ⟨φ, rfl, rfl⟩ := (GroupoidStr.π_eq_π_iff _).1 ((g_eq_iff R).1 h3)
  exact hz.2 (R.S.A.X.isSaturated_iff.1 (isSaturated_indexClassPart (isTameFredholm_rep hn hR).1 _) φ h2.1)

include h in
/-- The fixed data at a solution: an object with a chart and an isomorphism to the building over it. -/
theorem exists_floorData (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) :
    ∃ (x : R.S.A.X.PObj.Level 1) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (_ : Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x))), R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α ∧ R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet := by
  obtain ⟨x, hx⟩ := h.exists_level_obj hn hR hα
  obtain ⟨T⟩ := ChartTriv.nonempty R (R.S.A.X.PObj.levelVal 1 x)
  obtain ⟨f⟩ := buildingClass_eq.1 (hx.symm.trans (class_bld T))
  exact ⟨x, T, f, hx, (h.exists_level hR (isTameFredholm_rep hn hR).1 hα hx).choose_spec.2.1⟩

end ConsistentPerturbation

end SFT
