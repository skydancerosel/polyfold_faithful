import SFT.Perturbation.InductionStepProof

/-!
# The zero section as a perturbation

Blueprint for the consistent perturbations, 1.1, 1.2. `zeroForms δ` is the multisection `Λ₀(α, e) = 1` for `e = 0` and `0` otherwise, on isomorphism classes.

* **`consistentPerturbation_zero_iff`**: over the space of all buildings, `Λ₀` satisfies (P1)–(P4) and (P6), and for a representative `R` of `∂̄_J̃` it is a consistent perturbation if and only if `R` is in general position at every holomorphic building. So the conditions (P1)–(P4) and (P6), with the product formula, are satisfied together for every `H`, `J`, `δ` with `ModuliCompact δ`.

The condition on the right is strong: it asks for regularity also at constant maps from surfaces of positive genus. For this reason the statement is no example of a consistent perturbation; it is a check of the conditions (P1)–(P4) and (P6).

* `ConsistentPerturbationIndep δ` (the statement): the notion does not depend on the representative of `∂̄_J̃`. Only (P1) and (P5) refer to the representative. It is proved for `n ≥ 2` in `RepresentativeChange.lean` (`consistentPerturbationIndep`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

open Classical in
variable (δ) in
/-- **The multisection of the zero section**: `1` at `[α, 0]`, `0` elsewhere. -/
def zeroForms (w : FormSpace δ) : ℚ≥0 := if ∃ α : Building H 3 (δ.δ 0).δ, formClass α 0 = w then 1 else 0

open Classical in
theorem zeroForms_formClass (α : Building H 3 (δ.δ 0).δ) (e : α.Forms) : zeroForms δ (formClass α e) = if e = 0 then 1 else 0 := by
  refine if_congr ⟨?_, fun h => ⟨α, by rw [h]⟩⟩ rfl rfl
  rintro ⟨β, h⟩
  obtain ⟨f, hf⟩ := Building.exists_iso_of_π_pair (e := (0 : β.Forms).down) (e' := e.down) h
  exact ULift.ext _ _ (hf.symm.trans (map_zero _))

theorem zeroForms_pos {α : Building H 3 (δ.δ 0).δ} {e : α.Forms} : 0 < zeroForms δ (formClass α e) ↔ e = 0 := by
  classical
  rw [zeroForms_formClass]
  by_cases h : e = 0
  · rw [if_pos h]; exact iff_of_true one_pos h
  · rw [if_neg h]; exact iff_of_false (lt_irrefl _) h

/-- The value of `Λ` at a vector `w` over `x`, in a trivialization. -/
theorem pullΛ_eq_form (R : CRRep δ) (Λ : FormSpace δ → ℚ≥0) {x : R.S.A.Obj} (T : ChartTriv R x) (w : R.S.A.P ⁻¹' {x}) : pullΛ R Λ w = Λ (formClass (T.bld x) (Forms.up _ (T.form x w))) := by
  rw [pullΛ, ChartTriv.π_form T.mem w]
  exact congrArg Λ ((Building.π_pair_act (Building.Iso.refl _) _ none _).trans (by rw [Building.Iso.act_refl]; rfl))

theorem form_eq_zero_iff {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x) (w : R.S.A.P ⁻¹' {x}) : Forms.up _ (T.form x w) = 0 ↔ w = 0 := by
  constructor
  · intro h
    have h1 : T.form x w = 0 := congrArg ULift.down h
    exact ChartTriv.form_injective T T.mem (h1.trans (map_zero _).symm)
  · intro h
    have h1 : T.form x w = 0 := (congrArg (T.form x) h).trans (map_zero _)
    exact ULift.ext _ _ h1

/-- In a model `Λ₀` is the multisection of the zero section. -/
theorem pullΛ_zeroForms (R : CRRep δ) (w : R.S.A.W) : pullΛ R (zeroForms δ) w = zeroMultisection R.S.A w := by
  classical
  obtain ⟨T⟩ := ChartTriv.nonempty R (R.S.A.P w)
  refine (pullΛ_eq_form R (zeroForms δ) T ⟨w, rfl⟩).trans ?_
  rw [zeroForms_formClass]
  exact if_congr ((form_eq_zero_iff T ⟨w, rfl⟩).trans Subtype.ext_iff) rfl rfl

/-- `e = 0` if and only if `e = 0` on the trivial cylinders and on all other pieces. -/
theorem eq_zero_iff_resForm {α : Building H 3 (δ.δ 0).δ} {e : α.Forms} : e = 0 ↔ VanishesOnCyl e ∧ ∀ p, α.resForm p e = 0 := by
  constructor
  · rintro rfl
    exact ⟨fun _ _ => rfl, fun p => by simpa using α.resForm_smul p 0 0⟩
  · rintro ⟨h, h'⟩
    refine ULift.ext _ _ (Subtype.ext (funext fun z => ?_))
    by_cases hz' : α.data.IsTrivialCyl z
    · exact h z hz'
    obtain ⟨c, hz⟩ := exists_pieceSet hz'
    rw [← show range (α.pieceIncl c) = pieceSet c from α.dom.range_incl _] at hz
    obtain ⟨y, rfl⟩ := hz
    refine ContinuousLinearMap.ext fun v => ?_
    have h2 := α.resForm_eval c e y v
    rw [h' c] at h2
    exact h2.symm

/-- **The zero section satisfies (P1)–(P4) and (P6)** over all buildings, and (P5) means that `∂̄_J̃` is in general position at the holomorphic buildings. -/
theorem consistentPerturbation_zero_iff (hc : ModuliCompact δ) (R : CRRep δ) :
    ConsistentPerturbation R univ (zeroForms δ) ↔ ∀ x ∈ solutionSet R.S.A.P R.F, IsInGeneralPositionAt R.F (zeroMultisection R.S.A) x := by
  classical
  have hp : pullΛ R (zeroForms δ) = zeroMultisection R.S.A := funext (pullΛ_zeroForms R)
  have hs : ∀ x, 0 < zeroMultisection R.S.A (R.F x) ↔ x ∈ solutionSet R.S.A.P R.F := fun x => by
    have h1 : R.S.A.P (R.F x) = x := R.hF.1.1 x
    unfold zeroMultisection
    rw [h1]
    change _ ↔ R.F x = fiberZero R.S.A.P x
    split_ifs with h <;> simp [h]
  refine ⟨fun h x hx => hp ▸ h.generalPos x (mem_univ _) (by rw [hp]; exact (hs x).2 hx), fun h => ?_⟩
  constructor
  case isOpen => exact isOpen_univ
  case hol => exact fun _ _ => mem_univ _
  case multi => rw [hp]; exact ⟨fun q _ _ => isWFunctor_zeroMultisection R.S.A q, fun x _ => (scPlusGermClass R.S.A).zero x⟩
  case product =>
    intro α _ _ e
    unfold IsProductAt
    by_cases h1 : VanishesOnCyl e
    · rw [if_pos h1]
      by_cases h2 : ∀ p, α.resForm p e = 0
      · rw [zeroForms_formClass, if_pos (eq_zero_iff_resForm.2 ⟨h1, h2⟩)]
        exact (Finset.prod_eq_one fun p _ => (zeroForms_formClass _ _).trans (if_pos (h2 p))).symm
      · rw [zeroForms_formClass, if_neg fun h => h2 (eq_zero_iff_resForm.1 h).2]
        obtain ⟨p, hp⟩ := not_forall.1 h2
        exact (Finset.prod_eq_zero (Finset.mem_univ p) ((zeroForms_formClass _ _).trans (if_neg hp))).symm
    · rw [if_neg h1, zeroForms_formClass, if_neg fun h => h1 (eq_zero_iff_resForm.1 h).1]
  case solution_iff =>
    intro α
    refine (and_iff_right (mem_univ _)).trans (zeroForms_pos.trans (eq_zero_iff_resForm.trans (and_congr Iff.rfl (forall_congr' fun p => ?_))))
    rw [resForm_cr]
    exact zeroForms_pos.symm.trans (and_iff_right (mem_univ _)).symm
  case compact =>
    intro a
    convert isCompact_solutionSet_class hc a using 1
    ext z
    constructor
    · rintro ⟨α, rfl, h1, -, h2⟩
      exact ⟨(mem_solutionSet_dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions (α, none)).2 (cr_eq_zero_iff.1 (zeroForms_pos.1 h2)), mem_classSet_iff.2 h1⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨α, rfl⟩ := exists_buildingClass z
      exact ⟨α, rfl, mem_classSet_iff.1 h2, mem_univ _, zeroForms_pos.2 (cr_eq_zero_iff.2 ((mem_solutionSet_dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions (α, none)).1 h1))⟩
  case generalPos =>
    intro x _ hx
    rw [hp] at hx ⊢
    exact h x ((hs x).1 hx)
  case maxHeight_ne_zero => exact fun α _ h1 => maxHeight_ne_zero_iff.2 ⟨α, cr_eq_zero_iff.1 (zeroForms_pos.1 h1), rfl⟩

variable (δ) in
/-- **The notion does not depend on the representative of `∂̄_J̃`** (the statement; the proof for `n ≥ 2` is `consistentPerturbationIndep` in `RepresentativeChange.lean`). (P2)–(P4) and (P6) do not refer to `R`; for (P1) and (P5) the equivalence of two representatives of one section carries sc⁺-multisections and general position from one model to the other. -/
def ConsistentPerturbationIndep : Prop :=
  ∀ R R' : CRRep δ, ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions → ⟦R'⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions →
    ∀ (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0), ConsistentPerturbation R 𝒰 Λ → ConsistentPerturbation R' 𝒰 Λ

end SFT
