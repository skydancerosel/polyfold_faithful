import SFT.MarkedInvariance.BlockIntegral
import SFT.OverField.BlockInvariance
import SFT.Marked.ClassPieces
import SFT.SectionIndex.ParityIndex
import SFT.Invariance.HolomorphicMonomials

/-!
# The integrals over the blocks as a family of words

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 16, 18.

* `ModuliCompact.finite_invariants_marks_le`: finitely many invariants of holomorphic buildings with at most `r` marked points have bounded periods `T(P)`, bounded area and `-χ` bounded above.
* **`SpherePerturbation.blockFam`**: the family `G` of all blocks. The index is a class `y` of `b ⊔ c` with only the three marked points of `c`; `G.c y w` is the integral of `τ ∧ Ω_w(b)` for the class with `|w|` further marked points, divided by the number `κ`. The exponent of `ħ` is `∑ (g - 1)` over the components of `b`.
  The parity of the words is `0`, since `ind D(b ⊔ c) = deg η + deg w + 1` and `deg η` is odd.
* `partsOff y`: the number of the components of `b`. **`SpherePerturbation.connFam`** `= G.layer partsOff 1`: the family `F` of the connected blocks.
* **`connFam_isElementary`**, **`connFam_low`**: the area is not negative, the periods at the negative ends are bounded, `1 ≤ -χ(b) + |w|` for area `0`, and the exponent of `ħ` is at least `-1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat NNReal
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q]

/-! ## 1. Invariants -/

section Bounds

variable {δ : WeightSequence J}

/-- **Finitely many invariants** of holomorphic buildings with at most `r` marked points have bounded periods `T(P)`, bounded area and `-χ` bounded above. -/
theorem ModuliCompact.finite_invariants_marks_le (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (r : ℕ) (C : ℝ) :
    {t : Invariants H | maxHeight δ t ≠ 0 ∧ t.1.2.2 ≤ r ∧ totalPeriod t.2.2 ≤ C ∧ t.1.1 ≤ C ∧ (-t.1.2.1 : ℝ) ≤ C}.Finite := by
  obtain ⟨K, hK0, hK⟩ := exists_period_bound J
  have hP := finite_totalPeriod_le (H := H) hN C
  have hNe := finite_totalPeriod_le (H := H) hN (C + K * C)
  obtain ⟨p, hp⟩ := (hP.image Multiset.card).bddAbove
  obtain ⟨q, hq⟩ := (hNe.image Multiset.card).bddAbove
  obtain ⟨M, hM⟩ := hc.exists_card_small_le C (r + (q + p))
  refine ((((finite_Icc (-⌊C⌋) (2 * (M : ℤ))).prod (finite_Iic r)).prod (hNe.prod hP)).biUnion fun x _ => hc.finite_inv_le (x.1.1, x.1.2) (x.2.1, x.2.2) C).subset ?_
  rintro t ⟨h0, h1, h2, h3, h4⟩
  obtain ⟨γ, hγ, rfl⟩ := maxHeight_ne_zero_iff.1 h0
  have hPm : γ.inv.2.2 ∈ {s : Multiset (OrbitsStar H) | none ∉ s ∧ totalPeriod s ≤ C} := ⟨γ.none_notMem_pos, h2⟩
  have hNm : γ.inv.2.1 ∈ {s : Multiset (OrbitsStar H) | none ∉ s ∧ totalPeriod s ≤ C + K * C} := by
    refine ⟨γ.none_notMem_neg, ?_⟩
    have h5 := (abs_le.1 (hK δ γ hγ)).1
    linarith [mul_le_mul_of_nonneg_left h3 hK0]
  have h6 : -⌊C⌋ ≤ γ.inv.1.2.1 := by
    have h7 : -γ.inv.1.2.1 ≤ ⌊C⌋ := Int.le_floor.2 (by push_cast; exact h4)
    linarith
  have h8 : γ.inv.1.2.1 ≤ 2 * (M : ℤ) := by
    have h9 := hM γ hγ h3 (by rw [add_assoc]; exact add_le_add h1 (add_le_add (hq ⟨_, hNm, rfl⟩) (hp ⟨_, hPm, rfl⟩)))
    have h10 := sum_euler_le _ γ.genera_nonneg
    have h11 := γ.euler_eq
    omega
  exact mem_biUnion (show ((γ.inv.1.2.1, γ.inv.1.2.2), γ.inv.2.1, γ.inv.2.2) ∈ _ from ⟨⟨⟨h6, h8⟩, h1⟩, hNm, hPm⟩) ⟨rfl, rfl, h3, h0⟩

/-- A building of area `0` has `1 ≤ -χ + m`. -/
theorem Building.one_le_of_area_eq_zero (γ : Building H 3 (δ.δ 0).δ) (hA : γ.inv.1.1 = 0) : (1 : ℤ) ≤ -γ.inv.1.2.1 + γ.inv.1.2.2 := by
  obtain ⟨x, -, hx⟩ := γ.isBuilding.nontrivial 0 (Nat.zero_le _)
  exact γ.isBuilding.one_le_of_partArea_eq_zero le_rfl (δ.δ 0).pos isClopen_univ hA (mem_univ x) hx

/-- There is no building with the invariant `0`. -/
theorem maxHeight_zero_inv : maxHeight δ (0 : Invariants H) = 0 := by
  by_contra h
  obtain ⟨γ, -, h1⟩ := maxHeight_ne_zero_iff.1 h
  have h2 := γ.one_le_of_area_eq_zero (congrArg (fun t => t.1.1) h1)
  rw [h1] at h2
  have h3 : (1 : ℤ) ≤ -0 + ((0 : ℕ) : ℤ) := h2
  simp at h3

theorem sum_map_euler (s : Multiset ℤ) : (s.map fun g => 2 - 2 * g).sum = 2 * (Multiset.card s : ℤ) - 2 * s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons g s ih => rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.sum_cons, ih]; push_cast; ring

end Bounds

variable [HasProperEmbedding E Q] {δ : WeightSequence J} {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0}

/-- The parity of a word is the sum of the parities of the ends. -/
theorem parity_eq_sum_opar' (hN : H.IsNondegenerate) (par : orbits H → ZMod 2) {s : Multiset (OrbitsStar H)} {l : List (Good H)} (hs : ((l.map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) :
    Weyl.parity (vars hN par) l = (s.map (opar par)).sum := by
  rw [← hs]
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
  by_cases h : par g.1 = 1
  · exact (if_pos h).trans h.symm
  · exact (if_neg h).trans ((show ∀ a : ZMod 2, a ≠ 1 → a = 0 by decide) _ h).symm

/-- The parity of the letter of a form is that of its degree. -/
theorem formPar_odd' {τ : Type*} (d : τ → ℕ) (i : τ) : Weyl.formPar (fun i => Odd (d i)) i = (d i : ZMod 2) := by
  classical
  unfold Weyl.formPar
  split_ifs with h
  · exact (ZMod.natCast_eq_one_iff_odd.2 h).symm
  · exact (ZMod.natCast_eq_zero_iff_even.2 (Nat.not_odd_iff_even.1 h)).symm

/-- The number of the components of `b`, for a class of `b ⊔ c`. -/
def BClass.partsOff (y : BClass H) : ℕ := y.numParts - 1

/-- The exponent `∑ (g - 1)` over the components of `b`, for a class of `b ⊔ c`; the genus of `c` is `0`. -/
def BClass.hOff (y : BClass H) : ℤ := y.1.1.sum - Multiset.card y.1.1 + 1

namespace SpherePerturbation

variable (h : SpherePerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) {k : ℕ} (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η)
  (L : Multiset (OrbitsStar H) → List (Good H)) (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (κ : ℝ)

/-! ## 2. The coefficients -/

/-- **The coefficient `c(y, w)` of the blocks**: `κ⁻¹ ∫ τ ∧ Ω_w(b)` over the solutions `b ⊔ c` of the class `y` with `|w|` further marked points, for the lists given by `L`; `y` has the three marked points of `c`. -/
def blockCoeff (y : BClass H) (w : List τ) : ℝ :=
  if y.1.2.1 = 3 then h.over.blockIntegral hn hR 𝔉 hρ Θ β hΘ hβ η hη (y.withMarks (w.length + 3)) ((L y.1.2.2.1).map fun g => some g.1) ((L y.1.2.2.2).map fun g => some g.1) w / κ else 0

variable {y : BClass H} {w : List τ}

/-- The coefficient for a class with the three marked points of `c`. -/
theorem blockCoeff_eq (hy : y.1.2.1 = 3) : h.blockCoeff hn hR 𝔉 hρ Θ β hΘ hβ η hη L κ y w =
    h.over.blockIntegral hn hR 𝔉 hρ Θ β hΘ hβ η hη (y.withMarks (w.length + 3)) ((L y.1.2.2.1).map fun g => some g.1) ((L y.1.2.2.2).map fun g => some g.1) w / κ := if_pos hy

/-- **A coefficient which is not zero** belongs to a solution `α = b ⊔ c`. -/
theorem exists_of_blockCoeff_ne (hc : h.blockCoeff hn hR 𝔉 hρ Θ β hΘ hβ η hη L κ y w ≠ 0) : y.1.2.1 = 3 ∧ (y.withMarks (w.length + 3)).HasGoodEnds 𝔉.orbPar ((L y.1.2.2.1).map fun g => some g.1) ((L y.1.2.2.2).map fun g => some g.1) ∧
    ∃ α : Building H 3 (δ.δ 0).δ, α.cls = y.withMarks (w.length + 3) ∧ IsSolutionFor 𝒰 Λ α ∧ HasInd R α ((k + wordDeg d w : ℕ) + 1) ∧ α.HasSphere := by
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hc
  obtain ⟨h3, α, h4, h5, h6, h7, -⟩ := h.over.exists_solution_of_blockIntegral hn hR 𝔉 hρ Θ β hΘ hβ η hη (div_ne_zero_iff.1 h2).1
  exact ⟨h1, h3, α, h4, h5, h6, h7⟩

include h hn in
/-- The invariant `t` of `b` for a solution `b ⊔ c`: either `b` is empty, or there is a holomorphic building with the invariant `t`. -/
theorem exists_inv {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (e : α.cls = y.withMarks (w.length + 3)) : ∃ t : Invariants H, (t = 0 ∨ maxHeight δ t ≠ 0) ∧ α.inv = t + sphereInv ∧
    y.2 = t.1.1 ∧ y.1.2.2 = t.2 ∧ t.1.2.2 = w.length ∧ 2 * y.hOff + Multiset.card y.1.2.2.1 + Multiset.card y.1.2.2.2 = -t.1.2.1 := by
  obtain ⟨t, h1, h2⟩ : ∃ t : Invariants H, (t = 0 ∨ maxHeight δ t ≠ 0) ∧ α.inv = t + sphereInv := by
    rcases h.inv α hα with h1 | ⟨t, h1, h2⟩
    · exact ⟨0, .inl rfl, h1.trans (zero_add _).symm⟩
    · exact ⟨t, .inr h1, h2⟩
  have h3 := α.inv_cls
  rw [e, h2] at h3
  have h4 : y.2 = t.1.1 := (congrArg (fun t => t.1.1) h3).trans (add_zero _)
  have h5 : y.1.2.2 = t.2 := (congrArg (fun t => t.2) h3).trans (add_zero _)
  have h6 : w.length + 3 = t.1.2.2 + 3 := congrArg (fun t => t.1.2.2) h3
  have h7 : (y.1.1.map fun g => 2 - 2 * g).sum - Multiset.card y.1.2.2.1 - Multiset.card y.1.2.2.2 = t.1.2.1 + 2 := congrArg (fun t => t.1.2.1) h3
  rw [sum_map_euler] at h7
  refine ⟨t, h1, h2, h4, h5, by omega, ?_⟩
  unfold BClass.hOff
  omega

/-! ## 3. The family of all blocks -/

variable (hk : Odd k) (hN : H.IsNondegenerate) {K : ℝ≥0} (hK : ∀ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic → |totalPeriod γ.inv.2.2 - totalPeriod γ.inv.2.1| ≤ K * γ.inv.1.1)

theorem sumT_list (par : orbits H → ZMod 2) {l : List (Good H)} {s : Multiset (OrbitsStar H)} (hs : s = ((l.map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H))) : (l.map (vars hN par).T).sum = totalPeriod s := by
  rw [hs, totalPeriod, Multiset.map_coe, Multiset.sum_coe, List.map_map]; rfl

include hK in
theorem inv_bounds {t : Invariants H} (ht : t = 0 ∨ maxHeight δ t ≠ 0) : 0 ≤ t.1.1 ∧ totalPeriod t.2.1 ≤ totalPeriod t.2.2 + K * t.1.1 := by
  rcases ht with rfl | ht
  · refine ⟨le_rfl, ?_⟩
    change totalPeriod 0 ≤ totalPeriod 0 + K * (0 : ℝ)
    rw [mul_zero, add_zero]
  · obtain ⟨γ, hγ, rfl⟩ := maxHeight_ne_zero_iff.1 ht
    have h1 := (abs_le.1 (hK γ hγ)).1
    exact ⟨γ.area_nonneg, by linarith⟩

theorem length_list {l : List (Good H)} {s : Multiset (OrbitsStar H)} (hs : s = ((l.map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H))) : l.length = Multiset.card s := by
  rw [hs, Multiset.coe_card, List.length_map]

/-- **The family `G` of all blocks**: the coefficients `κ⁻¹ ∫ τ ∧ Ω_w(b)` for all classes of `b ⊔ c`. The words have the parity `0`. -/
def blockFam : Weyl.MarkedFam (vars hN 𝔉.orbPar) K (fun i => Odd (d i)) ℝ 0 (BClass H) where
  N y := L y.1.2.2.1
  P y := L y.1.2.2.2
  h y := y.hOff
  A y := y.2
  c := h.blockCoeff hn hR 𝔉 hρ Θ β hΘ hβ η hη L κ
  swap y l i j l' := by
    unfold blockCoeff
    split_ifs with h3
    · have e : (l ++ i :: j :: l').length = (l ++ j :: i :: l').length := by simp
      rw [e, h.over.blockIntegral_swap, formPar_odd', formPar_odd', ← Nat.cast_mul, Weyl.χ_natCast]
      push_cast
      ring
    · rw [mul_zero]
  par y w hv := by
    obtain ⟨-, h1, α, h2, -, h4, -⟩ := h.exists_of_blockCoeff_ne hn hR 𝔉 hρ Θ β hΘ hβ η hη L κ hv
    obtain ⟨e⟩ := nonempty_numDeco (bp := 𝔉.basePoint) le_rfl (δ.δ 0).pos (δ.δ 0).lt 𝔉.isBase_basePoint α
    have h3 := hasInd_parity hn hR (isTameFredholm_rep hn hR).1 h4 e.toDeco
    have e1 : y.1.2.2.1 = α.cls.1.2.2.1 := (congrArg (fun a : BClass H => a.1.2.2.1) h2).symm
    have e2 : y.1.2.2.2 = α.cls.1.2.2.2 := (congrArg (fun a : BClass H => a.1.2.2.2) h2).symm
    have g1 : AllGood y.1.2.2.1 := h1.goodN.1
    have g2 : AllGood y.1.2.2.2 := h1.goodP.1
    rw [parity_eq_sum_opar' hN _ (hL _ g1), parity_eq_sum_opar' hN _ (hL _ g2), e1, e2, cls_neg e.toDeco, cls_pos e.toDeco, Weyl.wpar_eq_wordDeg (formPar_odd' d), 𝔉.orbPar_eq, Multiset.map_coe, Multiset.sum_coe, Multiset.map_coe, Multiset.sum_coe, List.map_map, List.map_map,
      ← List.sum_append, ← List.map_append]
    refine h3.trans ?_
    have h5 : (k : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.2 hk
    push_cast
    rw [h5, add_right_comm, show (1 : ZMod 2) + 1 = 0 from rfl]
  period := by
    refine ⟨0, fun y w hv => ?_⟩
    obtain ⟨-, h1, α, h2, h3, -⟩ := h.exists_of_blockCoeff_ne hn hR 𝔉 hρ Θ β hΘ hβ η hη L κ hv
    obtain ⟨t, h4, -, h5, h6, -⟩ := h.exists_inv hn h3 h2
    obtain ⟨h7, h8⟩ := inv_bounds hK h4
    rw [sumT_list hN _ h1.eqN, sumT_list hN _ h1.eqP, add_zero, neg_zero, h5]
    change 0 ≤ t.1.1 ∧ totalPeriod y.1.2.2.1 ≤ totalPeriod y.1.2.2.2 + K * t.1.1
    rw [h6]
    exact ⟨h7, h8⟩
  finite C := by
    have h0 : ({0} ∪ {t : Invariants H | maxHeight δ t ≠ 0 ∧ t.1.2.2 ≤ ⌈C⌉₊ ∧ totalPeriod t.2.2 ≤ C ∧ t.1.1 ≤ C ∧ (-t.1.2.1 : ℝ) ≤ C}).Finite := (finite_singleton _).union ((moduliCompact hn δ).finite_invariants_marks_le hN _ C)
    refine ((h0.biUnion fun t _ => h.finite_cls (t + sphereInv)).image fun a => a.withMarks 3).subset ?_
    rintro y ⟨w, hv, c1, c2, c3⟩
    obtain ⟨h9, h1, α, h2, h3, -⟩ := h.exists_of_blockCoeff_ne hn hR 𝔉 hρ Θ β hΘ hβ η hη L κ hv
    obtain ⟨t, h4, h4', h5, h6, h7, h8⟩ := h.exists_inv hn h3 h2
    rw [sumT_list hN _ h1.eqP] at c1
    rw [length_list h1.eqN, length_list h1.eqP] at c3
    change ((2 * y.hOff + Multiset.card y.1.2.2.1 + Multiset.card y.1.2.2.2 + w.length : ℤ) : ℝ) ≤ C at c3
    change totalPeriod y.1.2.2.2 + _ ≤ C at c1
    have hw : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
    have hp := totalPeriod_nonneg y.1.2.2.2
    refine ⟨α.cls, mem_biUnion (x := t) ?_ ⟨α, h3, h4', rfl⟩, ?_⟩
    · refine h4.imp id fun h4 => ⟨h4, ?_, ?_, ?_, ?_⟩
      · rw [h7]; exact_mod_cast (show (w.length : ℝ) ≤ C by linarith).trans (Nat.le_ceil C)
      · rw [← h6]; linarith
      · exact h5 ▸ c2
      · rw [h8] at c3; push_cast at c3; linarith
    · change α.cls.withMarks 3 = y
      rw [h2]
      exact congrArg (fun r => (((y.1.1, r, y.1.2.2), y.2) : BClass H)) h9.symm

/-- **The family `F` of the connected blocks** `b`, for `b ⊔ c`. No connected component of `b` is a constant sphere with exactly three marked points, since the marked sphere `c` is the only part of this type (`HasSphere`). Constant spheres with four or more marked points do occur. -/
def connFam : Weyl.MarkedFam (vars hN 𝔉.orbPar) K (fun i => Odd (d i)) ℝ 0 (BClass H) := (h.blockFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL κ hk hN hK).layer BClass.partsOff 1

/-! ## 4. The connected blocks -/

/-- **The invariants of the connected blocks satisfy the conditions for the exponential.** -/
theorem connFam_isElementary : (h.connFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL κ hk hN hK).IsElementary := by
  have key : ∀ (y : BClass H) (w : List τ), (h.connFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL κ hk hN hK).c y w ≠ 0 → (0 ≤ y.2 ∧ ((L y.1.2.2.1).map (vars hN 𝔉.orbPar).T).sum ≤ ((L y.1.2.2.2).map (vars hN 𝔉.orbPar).T).sum + K * y.2) ∧
      (y.2 = 0 → 1 ≤ 2 * y.hOff + (L y.1.2.2.1).length + (L y.1.2.2.2).length + w.length) := fun y w hv => by
    obtain ⟨hy, hv⟩ := (@ite_ne_right_iff _ _ (Classical.propDecidable _) _ _).1 hv
    obtain ⟨-, h1, α, h2, h3, -⟩ := h.exists_of_blockCoeff_ne hn hR 𝔉 hρ Θ β hΘ hβ η hη L κ hv
    obtain ⟨t, h4, h4', h5, h6, h7, h8⟩ := h.exists_inv hn h3 h2
    rw [sumT_list hN _ h1.eqN, sumT_list hN _ h1.eqP, length_list h1.eqN, length_list h1.eqP]
    change (0 ≤ y.2 ∧ totalPeriod y.1.2.2.1 ≤ totalPeriod y.1.2.2.2 + K * y.2) ∧ (y.2 = 0 → 1 ≤ 2 * y.hOff + Multiset.card y.1.2.2.1 + Multiset.card y.1.2.2.2 + w.length)
    refine ⟨by rw [h5, h6]; exact inv_bounds hK h4, fun h9 => ?_⟩
    have h10 : maxHeight δ t ≠ 0 := by
      refine h4.resolve_left fun h0 => ?_
      have h11 := (h.cond α h3).2
      rw [← eq_bInv h4', h0, maxHeight_zero_inv, zero_add] at h11
      have h12 : α.cls.numParts = y.numParts := (congrArg BClass.numParts h2).trans rfl
      have h13 : α.cls.numParts ≤ 1 := by exact_mod_cast h11
      have h14 : y.numParts - 1 = 1 := hy
      omega
    obtain ⟨γ, -, rfl⟩ := maxHeight_ne_zero_iff.1 h10
    have h11 := γ.one_le_of_area_eq_zero (h5 ▸ h9)
    rw [h8, ← h7]
    exact h11
  exact ⟨fun y w hv => (key y w hv).1.1, fun y w hv => (key y w hv).1.2, fun y w hv => (key y w hv).2⟩

/-- **The exponent of `ħ` of a connected block is at least `-1`.** -/
theorem connFam_low (y : BClass H) (w : List τ) (hv : (h.connFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL κ hk hN hK).c y w ≠ 0) : -1 ≤ (h.connFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL κ hk hN hK).h y := by
  obtain ⟨hy, hv⟩ := (@ite_ne_right_iff _ _ (Classical.propDecidable _) _ _).1 hv
  obtain ⟨-, -, α, h2, -⟩ := h.exists_of_blockCoeff_ne hn hR 𝔉 hρ Θ β hΘ hβ η hη L κ hv
  have h3 : 0 ≤ y.1.1.sum := by
    have h4 : (0 : ℤ) ≤ α.cls.1.1.sum := Multiset.sum_nonneg α.genera_nonneg
    rwa [h2] at h4
  change -1 ≤ y.1.1.sum - Multiset.card y.1.1 + 1
  have h5 : Multiset.card y.1.1 - 1 = 1 := hy
  omega

end SpherePerturbation

end SFT
