import SFT.Invariance.ZeroBranch
import SFT.Invariance.LowOrderTerms

/-!
# Coefficients of the Hamiltonian for a perturbation which is zero on a class

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 to 18.

A monomial `q^N p^P ħ^h T^A` determines the class of the connected curves which contribute to it: the genus is `h + 1`, and there are no marked points. So the coefficient of the Hamiltonian at this monomial is a sum over the rigid curves of one class.

* `Building.cls_eq_of_inv_eq`: connected buildings with the same invariant `((A, χ, r), N, P)` have the same class. **`cls_eq_of_contrib_ne`**: if two connected buildings without marked points contribute to the same monomial, then they have the same class.
* **`RigidCount.hamiltonian_apply_of_unique`**: if one class of buildings contributes to a monomial, then the coefficient is `± σ / #Aut`.
* **`hamiltonian_apply_eq_or_of_zero`**: let the perturbation be zero on the class of a connected holomorphic building `α` of index `1` without marked points, and let each holomorphic building of this class be isomorphic to `α`. If the monomial of `α` does not contain an odd variable twice, then the coefficient of the Hamiltonian at this monomial is `1 / #Aut α` or `- 1 / #Aut α`.
* **`hamiltonian_apply_eq_or`**: the same for every perturbation, if one perturbation is zero on the class of `α`, `χ(α) = -1`, and the area of `α` is less than that of the unstable components which are not trivial cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization SFT.Perturbation SFT.Orientation StrongPolyfoldBundle Building ConsistentPerturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}

/-! ## 1. The monomial determines the class -/

/-- **Connected buildings with the same invariant have the same class.** -/
theorem Building.cls_eq_of_inv_eq {α β : Building H 3 (δ.δ 0).δ} (hα : α.cls.IsConn) (hβ : β.cls.IsConn) (h : α.inv = β.inv) : α.cls = β.cls := by
  obtain ⟨x, -, -⟩ := α.isBuilding.nontrivial 0 (Nat.zero_le _)
  obtain ⟨y, -, -⟩ := β.isBuilding.nontrivial 0 (Nat.zero_le _)
  have h1 : α.cls = _ := α.class_eq x fun z => pieceOf_eq_of_isConn hα _ _
  have h2 : β.cls = _ := β.class_eq y fun z => pieceOf_eq_of_isConn hβ _ _
  rw [h1, h2, h]

variable {par : orbits H → ZMod 2} {bp : orbits H → Q}

/-- The monomial of a connected building without marked points has the invariant of the building. -/
theorem monInv_cnt {α : Building H 3 (δ.δ 0).δ} (hm : α.data.mark = ∅) (hc : α.cls.IsConn) (hg : EndsGood α) (d : Deco bp α) :
    monInv (⟨Weyl.cnt (goodWord α d.N), Weyl.cnt (goodWord α d.P), α.cls.1.1.sum - 1, α.cls.2⟩ : Weyl.Mon (Good H)) = α.inv := by
  have hN : α.inv.2.1 = ((goodWord α d.N).map fun g => (some g.1 : OrbitsStar H) : Multiset (OrbitsStar H)) := by
    rw [← map_orbit_goodWord fun x hx => hg x (Or.inr ((d.memN x).1 hx))]; exact labels_eq_coe d.nodupN d.memN _
  have hP : α.inv.2.2 = ((goodWord α d.P).map fun g => (some g.1 : OrbitsStar H) : Multiset (OrbitsStar H)) := by
    rw [← map_orbit_goodWord fun x hx => hg x (Or.inl ((d.memP x).1 hx))]; exact labels_eq_coe d.nodupP d.memP _
  obtain ⟨g, hg'⟩ := Multiset.card_eq_one.1 hc
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) (Prod.ext ((ends_cnt _).trans hN.symm) ((ends_cnt _).trans hP.symm))
  · have h2 := α.euler_eq
    rw [show α.type.1 = {g} from hg', Multiset.map_singleton, Multiset.sum_singleton, show α.type.2.2.1 = α.inv.2.1 from rfl, show α.type.2.2.2 = α.inv.2.2 from rfl, hN, hP, ← ends_cnt, ← ends_cnt, card_ends, card_ends] at h2
    change -(2 * (α.cls.1.1.sum - 1) + ((Weyl.cnt (goodWord α d.N)).degree : ℤ) + ((Weyl.cnt (goodWord α d.P)).degree : ℤ)) = _
    rw [h2, hg', Multiset.sum_singleton]; ring
  · exact ((congrArg ncard (inter_univ _)).trans (by rw [hm, ncard_empty]) : α.inv.1.2.2 = 0).symm

namespace Building.RigidCount

variable (C : RigidCount δ par bp) (hN : H.IsNondegenerate)

/-- A building which contributes to the monomial `m` has the invariant `monInv m`. -/
theorem inv_eq_of_contrib_ne {α : Building H 3 (δ.δ 0).δ} {d : Deco bp α} {m : Weyl.Mon (Good H)} (h : (C.contrib hN α d).1 m ≠ 0) : C.σ α d ≠ 0 ∧ α.inv = monInv m := by
  classical
  change (_ * _) * (Weyl.wordT _ _ _ _ _).1 m ≠ 0 at h
  have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have h2 := right_ne_zero_of_mul h
  obtain ⟨hg, h3⟩ := ite_ne_right_iff.1 h1
  have h4 := right_ne_zero_of_mul h3
  rw [Weyl.wordT_apply] at h2
  obtain ⟨⟨h5, -⟩, -⟩ := ite_ne_right_iff.1 h2
  obtain ⟨-, r2, r3, -⟩ := C.rigid α d h4
  refine ⟨h4, ?_⟩
  rw [h5]
  exact (monInv_cnt r2 r3 hg d).symm

/-- **The monomial determines the class.** -/
theorem cls_eq_of_contrib_ne {α β : Building H 3 (δ.δ 0).δ} {d : Deco bp α} {d' : Deco bp β} {m : Weyl.Mon (Good H)} (h : (C.contrib hN α d).1 m ≠ 0) (h' : (C.contrib hN β d').1 m ≠ 0) : α.cls = β.cls := by
  obtain ⟨h1, h2⟩ := C.inv_eq_of_contrib_ne hN h
  obtain ⟨h3, h4⟩ := C.inv_eq_of_contrib_ne hN h'
  exact Building.cls_eq_of_inv_eq (C.rigid _ _ h1).2.2.1 (C.rigid _ _ h3).2.2.1 (h2.trans h4.symm)

/-- **One curve.** Let `α` be a connected building of height one without marked points and with good ends, `m` a monomial with the invariant of `α` which does not contain an odd variable twice, and let all buildings of the class of `α` with `σ ≠ 0` be isomorphic to `α`. Then the coefficient at `m` is `± σ(α) / #Aut α`. -/
theorem hamiltonian_apply_of_unique (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) {α : Building H 3 (δ.δ 0).δ} (ht : α.data.top = 0) (hm : α.data.mark = ∅) (hc : α.cls.IsConn) (hg : EndsGood α)
    (hu : ∀ β d, C.σ β d ≠ 0 → β.cls = α.cls → Nonempty (Iso α β)) {m : Weyl.Mon (Good H)} (hi : monInv m = α.inv) (hr : m.IsReduced (vars hN par)) :
    (C.hamiltonian hN dec).1 m = wt α * C.σ α (dec α) ∨ (C.hamiltonian hN dec).1 m = -(wt α * C.σ α (dec α)) := by
  classical
  obtain ⟨f⟩ := toCl_eq_iff.1 (toCl_out α.toCl)
  have hx : α.toCl.out.data.top = 0 := f.symm.top.trans ht
  rw [hamiltonian_apply, finsum_eq_single _ (⟨α.toCl, hx⟩ : ClOne δ) fun x hne => ?_]
  · rw [C.contrib_congr hN f.symm (dec α) (dec α.toCl.out)]
    have h1 : m = ⟨Weyl.cnt (goodWord α (dec α).N), Weyl.cnt (goodWord α (dec α).P), α.cls.1.1.sum - 1, α.cls.2⟩ := monInv_injective (hi.trans (monInv_cnt hm hc hg (dec α)).symm)
    have h2 : (Weyl.wordT (vars hN par) (goodWord α (dec α).N) (goodWord α (dec α).P) (α.cls.1.1.sum - 1) α.cls.2).1 m = Weyl.χ (Weyl.ordExp (vars hN par) (goodWord α (dec α).N) + Weyl.ordExp (vars hN par) (goodWord α (dec α).P)) := by
      rw [Weyl.wordT_apply, if_pos ⟨h1, h1 ▸ hr⟩]
    have h3 : ∀ a : ZMod 2, Weyl.χ a = 1 ∨ Weyl.χ a = -1 := fun a => by unfold Weyl.χ; split_ifs; exacts [Or.inl rfl, Or.inr rfl]
    change ((if EndsGood α then wt α * C.σ α (dec α) else 0) * Weyl.χ _) * (Weyl.wordT _ _ _ _ _).1 m = _ ∨ ((if EndsGood α then wt α * C.σ α (dec α) else 0) * Weyl.χ _) * (Weyl.wordT _ _ _ _ _).1 m = _
    rw [h2, if_pos hg, mul_assoc, ← Weyl.χ_add]
    rcases h3 (Weyl.parity (vars hN par) (goodWord α (dec α).N) + (Weyl.ordExp (vars hN par) (goodWord α (dec α).N) + Weyl.ordExp (vars hN par) (goodWord α (dec α).P))) with h | h
    · left; rw [h, mul_one]
    · right; rw [h, mul_neg_one]
  · by_contra h0
    obtain ⟨h1, h2⟩ := C.inv_eq_of_contrib_ne hN h0
    obtain ⟨g⟩ := hu _ _ h1 (Building.cls_eq_of_inv_eq (C.rigid _ _ h1).2.2.1 hc (h2.trans hi))
    exact hne (Subtype.ext ((toCl_out x.1).symm.trans (toCl_eq_iff.2 ⟨g.symm⟩)))

end Building.RigidCount

/-! ## 2. The zero perturbation -/

variable {R : CRRep δ} {𝒟 : BClass H → ClassData δ}

/-- **One holomorphic curve and the zero perturbation.** Let `α` be a connected holomorphic building of index `1` without marked points and with good ends, let the perturbation be zero on the class of `α`, and let each holomorphic building of this class be isomorphic to `α`. If the monomial `m` with the invariant of `α` does not contain an odd variable twice, then the coefficient of the Hamiltonian at `m` is `1 / #Aut α` or `-1 / #Aut α`. -/
theorem hamiltonian_apply_eq_or_of_zero (hn : 2 ≤ n) (hN : H.IsNondegenerate) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (h : PerturbationData R 𝒟) (S : CountSigns R (unionU 𝒟) (unionΛ 𝒟) (czParity J) bp) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α)
    {α : Building H 3 (δ.δ 0).δ} (hα : α.IsHolomorphic) (hi : HasInd R α 1) (hm : α.data.mark = ∅) (hc : α.cls.IsConn) (hg : EndsGood α) (h0 : (𝒟 α.cls).Λ = zeroForms δ) (hu : ∀ β : Building H 3 (δ.δ 0).δ, β.IsHolomorphic → β.cls = α.cls → Nonempty (Iso α β))
    {m : Weyl.Mon (Good H)} (hinv : monInv m = α.inv) (hr : m.IsReduced (vars hN (czParity J))) :
    ((S.rigidCount (h.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonian hN dec).1 m = wt α ∨
      ((S.rigidCount (h.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonian hN dec).1 m = -wt α := by
  have hF := (isTameFredholm_rep hn hR).1
  have hP := h.consistent hn hR
  have hs : IsSolutionFor (unionU 𝒟) (unionΛ 𝒟) α := (h.solution_iff_of_zero fun _ => h0).2 hα
  have hrig : IsRigid R (unionU 𝒟) (unionΛ 𝒟) α := ⟨⟨hs, hi⟩, hc, hm⟩
  have h1 : S.count α (dec α) = 1 ∨ S.count α (dec α) = -1 :=
    S.toBranchSigns.count_eq_or_of_zero (hP.isCountable hR hF) hR hF (R.isOpen_over (isClopen_classSet α.cls).2) (PerturbationData.eq_zeroMultisection h0) (Or.inl hrig) hα
      (fun x hx => by change R.g x ∈ classSet δ α.cls; rw [hx]; exact mem_classSet_iff.2 rfl) (dec α)
  have h2 := RigidCount.hamiltonian_apply_of_unique (S.rigidCount hP hn hR hF (moduliCompact hn δ) hN (indOdd_czParity hn hR)) hN dec (hP.of_ind_one hR hF hs hi).1 hm hc hg (fun β d hβ hcls => ?_) hinv hr
  · rw [S.rigidCount_apply hP hn hR hF (moduliCompact hn δ) hN (indOdd_czParity hn hR) hrig] at h2
    rcases h1 with h1 | h1 <;> rw [h1] at h2
    · simpa only [mul_one] using h2
    · simpa only [mul_neg_one, neg_neg] using h2.symm
  · have hβ' : IsRigid R (unionU 𝒟) (unionΛ 𝒟) β := by
      by_contra h3
      exact hβ (S.rigidCount_zero hP hn hR hF (moduliCompact hn δ) hN (indOdd_czParity hn hR) h3 d)
    exact hu β ((h.solution_iff_of_zero fun _ => by rw [hcls]; exact h0).1 hβ'.1.1) hcls

/-- **One holomorphic curve and any perturbation.** Let `α` be as in `hamiltonian_apply_eq_or_of_zero`, with `ν(m) = 1` and area `< C`, and let the unstable components of holomorphic buildings which are not trivial cylinders have area `≥ C`. If one perturbation `𝒟₀` is zero on the class of `α`, then for each perturbation `𝒟` the coefficient at `m` is `1 / #Aut α` or `-1 / #Aut α`. -/
theorem hamiltonian_apply_eq_or [Nonempty Q] {C : ℝ} (hC : UnstableAreaGE δ C) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {𝒟₀ : BClass H → ClassData δ} (h₀ : PerturbationData R 𝒟₀) (h : PerturbationData R 𝒟)
    (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α) (S : CountSigns R (unionU 𝒟) (unionΛ 𝒟) (czParity J) 𝔉.basePoint) (hS : S.sgn = signOf (repOr hn hR 𝔉))
    {α : Building H 3 (δ.δ 0).δ} (hα : α.IsHolomorphic) (hi : HasInd R α 1) (hm : α.data.mark = ∅) (hc : α.cls.IsConn) (hg : EndsGood α) (h0 : (𝒟₀ α.cls).Λ = zeroForms δ) (hu : ∀ β : Building H 3 (δ.δ 0).δ, β.IsHolomorphic → β.cls = α.cls → Nonempty (Iso α β))
    (hν : α.inv.1.2.1 = -1) (hA : α.inv.1.1 < C) {m : Weyl.Mon (Good H)} (hinv : monInv m = α.inv) (hr : m.IsReduced (vars hN (czParity J))) :
    ((S.rigidCount (h.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonian hN dec).1 m = wt α ∨
      ((S.rigidCount (h.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonian hN dec).1 m = -wt α := by
  obtain ⟨K₀, hK⟩ := exists_expRel_perturbation J hn hN
  obtain ⟨S₀, -, e₀, -⟩ := hK K₀ le_rfl δ R hR 𝒟₀ 𝒟₀ h₀ h₀ 𝔉 dec
  have h1 : m.nu = 1 := by rw [← hinv] at hν; exact neg_injective hν
  have h2 : m.A < C := (congrArg (fun t : Invariants H => t.1.1) hinv).trans_lt hA
  rw [hamiltonian_eq_of_nu_le_one hn hN hC R hR 𝒟 𝒟₀ h h₀ 𝔉 dec S S₀ hS e₀ h1.le h2]
  exact hamiltonian_apply_eq_or_of_zero hn hN hR h₀ S₀ dec hα hi hm hc hg h0 hu hinv hr

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["hamiltonian_apply_eq_or_of_zero", "hamiltonian_apply_eq_or"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
