import SFT.Perturbation.InductionAssembly
import SFT.Perturbation.InductionZero
import SFT.Building.UnstableArea

/-!
# Perturbations which are zero on given classes

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13, 14 and 18.

The perturbations are constructed by an induction over the classes of buildings. If all holomorphic buildings of a connected class have one floor, then the perturbation of this class has no condition at products of solutions, and one can take the zero section, provided that `∂̄_J̃` is in general position at the holomorphic buildings of the class.

* **`exists_perturbationData_zero`**: let `Z` be a set of connected classes of height `≤ 1`, and let `∂̄_J̃` be in general position at the holomorphic buildings of the classes in `Z`. Then there are data `𝒟` of a perturbation (`PerturbationData`) with `Λ_a = zeroForms δ` and `U⁺_a` = all buildings of the class, for all `a ∈ Z` with a holomorphic building.
* `BClass.height_le_one`: a class with `-χ + #(marked points) ≤ 1` and area `< C` has height `≤ 1`, if the unstable components of holomorphic buildings which are not trivial cylinders have area `≥ C`.
* `PerturbationData.solution_iff_of_zero`: then the solutions of the class `a` are its holomorphic buildings.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}

/-- **Classes of height `≤ 1`.** -/
theorem BClass.height_le_one {C : ℝ} (h : UnstableAreaGE δ C) {a : BClass H} (hA : a.2 < C) (hν : -a.inv.1.2.1 + (a.1.2.1 : ℕ) ≤ 1) : a.height δ ≤ 1 := by
  refine iSup_le fun γ => ?_
  obtain ⟨γ, h1, h2⟩ := γ
  have h3 := h.top_le h1 (by rw [h2]; exact hA)
  rw [h2] at h3
  have h4 : (γ.data.top + 1 : ℤ) ≤ 1 := h3.trans hν
  have h5 : γ.data.top + 1 ≤ 1 := by exact_mod_cast h4
  exact_mod_cast h5

variable [HasProperEmbedding E Q]

section Step

variable {𝒟 : BClass H → ClassData δ} {R : CRRep δ} {a : BClass H}

/-- The solutions for the zero section are the pairs `(α, t)` with `α` holomorphic. -/
theorem mem_sols_zeroForms {U Up : Set (BldSpace δ)} {d : DiscFam δ} {α : Building H 3 (δ.δ 0).δ} {t : ℝ} : (buildingClass δ α, t) ∈ ClassData.sols ⟨U, Up, zeroForms δ, d⟩ ↔ buildingClass δ α ∈ U ∧ t ∈ Icc (0 : ℝ) 1 ∧ α.IsHolomorphic := by
  rw [ClassData.mem_sols]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, fun h => ⟨0, zeroForms_pos.2 rfl, ?_⟩⟩
  · rintro ⟨e, h1, h2⟩
    rw [zeroForms_pos.1 h1, smul_zero] at h2
    exact cr_eq_zero_iff.1 h2
  · rw [smul_zero]; exact cr_eq_zero_iff.2 h

/-- **The data of one class**: the zero section satisfies the conditions of the induction for a connected class of height `≤ 1`. -/
theorem exists_stepData_zero (hn : 2 ≤ n) (hc : ModuliCompact δ) (h : EarlierGood R stdRho 𝒟 a) (ha : a ∉ emptyClasses δ) (hconn : a.IsConn) (h1 : a.height δ ≤ 1)
    (hgp : ∀ x ∈ solutionSet R.S.A.P R.F, R.g x ∈ classSet δ a → IsInGeneralPositionAt R.F (zeroMultisection R.S.A) x) :
    ∃ D : ClassData δ, StepData R stdRho 𝒟 a D ∧ D.Up = classSet δ a ∧ D.Λ = zeroForms δ := by
  classical
  have hp : pullΛ R (zeroForms δ) = zeroMultisection R.S.A := funext (pullΛ_zeroForms R)
  have hP : prodSols 𝒟 a = ∅ := eq_empty_of_forall_notMem fun q ⟨α, _, h2, h3, _, h5⟩ => by
    have h6 := (DataKeys.le_ht (δ := δ) a α h2 fun p => h.notMem_empty ⟨_, (h5 p).1⟩).trans h1
    have h7 := h3 hconn
    have h8 : α.data.top + 1 ≤ 1 := by exact_mod_cast h6
    omega
  refine exists_stepData (stepStatements hn R) hc h ha (isClopen_classSet a).2 subset_rfl ?_ (fun α _ hα => mem_classSet_iff.2 hα) (fun x hx hpos => ?_) ?_ (fun α ht s => ?_) fun p t hpt => ?_
  · rw [hp]; exact (ebClass_witness R _).1
  · rw [hp] at hpos ⊢
    refine hgp x ?_ hx
    have h2 : R.S.A.P (R.F x) = x := R.hF.1.1 x
    unfold zeroMultisection at hpos
    rw [h2] at hpos
    change R.F x = fiberZero R.S.A.P x
    by_contra h3
    rw [if_neg h3] at hpos
    exact lt_irrefl _ hpos
  · convert (isCompact_solutionSet_class hc a).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)) using 1
    ext ⟨z, t⟩
    obtain ⟨α, rfl⟩ := exists_buildingClass z
    have h2 := mem_solutionSet_dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions (α, none)
    exact mem_sols_zeroForms.trans ⟨fun h => ⟨⟨h2.2 h.2.2, h.1⟩, h.2.1⟩, fun h => ⟨h.1.2, h.2, h2.1 h.1.1⟩⟩
  · rw [hP, mem_sols_zeroForms]
    refine iff_of_false (fun h2 => ?_) (notMem_empty _)
    have h3 := (le_maxHeight h2.2.2).trans_eq (α.height_cls.symm.trans (congrArg _ (mem_classSet_iff.1 h2.1)))
    have h4 : α.data.top + 1 ≤ 1 := by exact_mod_cast h3.trans h1
    have := ht hconn
    omega
  · rw [hP] at hpt; exact hpt.elim

end Step

/-- **Perturbations which are zero on the classes in `Z`.** The classes in `Z` are connected and have height `≤ 1`, and `∂̄_J̃` is in general position at their holomorphic buildings. -/
theorem exists_perturbationData_zero (hn : 2 ≤ n) (hc : ModuliCompact δ) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (Z : Set (BClass H)) (hconn : ∀ a ∈ Z, a.IsConn) (h1 : ∀ a ∈ Z, a.height δ ≤ 1)
    (hgp : ∀ x ∈ solutionSet R.S.A.P R.F, ∀ a ∈ Z, R.g x ∈ classSet δ a → IsInGeneralPositionAt R.F (zeroMultisection R.S.A) x) :
    ∃ 𝒟 : BClass H → ClassData δ, PerturbationData R 𝒟 ∧ ∀ a ∈ Z, a ∉ emptyClasses δ → (𝒟 a).Up = classSet δ a ∧ (𝒟 a).Λ = zeroForms δ := by
  classical
  have key : ∃ 𝒟 : BClass H → ClassData δ, (∀ a ∈ emptyClasses δ, 𝒟 a = ClassData.empty) ∧ ∀ a, a ∉ emptyClasses δ → IsGood R stdRho 𝒟 a ∧ (a ∈ Z → (𝒟 a).Up = classSet δ a ∧ (𝒟 a).Λ = zeroForms δ) := by
    refine exists_recursion (DataKeys.lt_wf (δ := δ)) (emptyClasses δ) (fun _ => (ClassData.empty : ClassData δ)) (fun 𝒟 a => IsGood R stdRho 𝒟 a ∧ (a ∈ Z → (𝒟 a).Up = classSet δ a ∧ (𝒟 a).Λ = zeroForms δ))
      (fun 𝒟 𝒟' a _ h0 h0' he hlt h => ⟨h.1.congr hc h0 h0' he hlt, he ▸ h.2⟩) (fun 𝒟 a ha h0 h => ?_) fun _ _ _ => DataKeys.Lt.trans
    have hE : EarlierGood R stdRho 𝒟 a := ⟨h0, fun b hb hlt => (h b hb hlt).1⟩
    by_cases hZ : a ∈ Z
    · obtain ⟨D, hD, d1, d2⟩ := exists_stepData_zero hn hc hE ha (hconn a hZ) (h1 a hZ) fun x hx hx' => hgp x hx a hZ hx'
      refine ⟨Function.update 𝒟 a D, fun b hb => Function.update_of_ne hb _ _, ?_, fun _ => ?_⟩
      · convert hD.isGood hc hE ha
      · rw [Function.update_self]; exact ⟨d1, d2⟩
    · obtain ⟨D, hD⟩ := inductionStep (stepStatements hn R) hn hc hR ha 𝒟 hE.1 hE.2
      refine ⟨Function.update 𝒟 a D, fun b hb => Function.update_of_ne hb _ _, ?_, fun h' => absurd h' hZ⟩
      convert hD
  obtain ⟨𝒟, h0, h2⟩ := key
  exact ⟨𝒟, ⟨h0, fun a ha => (h2 a ha).1⟩, fun a hZ ha => (h2 a ha).2 hZ⟩

/-- **The solutions of a class with the zero section are its holomorphic buildings.** -/
theorem PerturbationData.solution_iff_of_zero {R : CRRep δ} {𝒟 : BClass H → ClassData δ} (h : PerturbationData R 𝒟) {α : Building H 3 (δ.δ 0).δ} (h0 : α.cls ∉ emptyClasses δ → (𝒟 α.cls).Λ = zeroForms δ) :
    (buildingClass δ α ∈ unionU 𝒟 ∧ 0 < unionΛ 𝒟 (formClass α α.cr)) ↔ α.IsHolomorphic := by
  rw [mem_unionU h.empty h.good, unionΛ_formClass]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h0 (notMem_emptyClasses h.empty h1)] at h2
    exact cr_eq_zero_iff.1 (zeroForms_pos.1 h2)
  · intro h1
    have h2 := h1.cls_notMem
    rw [h0 h2]
    exact ⟨(h.good _ h2).hol α h1 rfl, zeroForms_pos.2 (cr_eq_zero_iff.2 h1)⟩

end SFT
