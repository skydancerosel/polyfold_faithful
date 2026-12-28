import SFT.MarkedInvariance.BlockFaceSums
import SFT.MarkedInvariance.SelectLengths

/-!
# The identity with one block for the integrals of closed forms

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2 to 2.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 16 and 18.

Let `Λ₀`, `Λ₁` be consistent perturbations, `Λ` a perturbation for the buildings `b ⊔ c` with a marked sphere `c` between them, `Θ_i` closed forms, `β_i` primitives, and `η` a closed form of odd degree. `H₀(t)` is the Hamiltonian for `(Λ₀, Θ)`, `H₁(t)` that for `(Λ₁, Θ + dβ)`, and `G` is the family of the blocks.

* `noConstSphere`: the words on a class, without the words of length `3` on the class of constant spheres. A curve of this kind next to a block would give two spheres `c`, and it does not occur at the faces. Constant spheres with four or more marked points do occur.
* `HasLocalBlockProducts`: the product formulas near the pairs of a curve and a block, for all invariants with good ends and all words.
* **`SpherePerturbation.blockBoundaryT`**: `BlockBoundaryT` for the families of `H₀(t)` and `H₁(t)` without the constant spheres with three marked points, and for the family of the blocks. The hypothesis is `HasLocalBlockProducts`.
* `noConstSphere_ends`: the class which is left out has no ends, so that `IsBlockData.isoOverCoeff_of_select` applies: its term contains only `t_i`, `ħ` and `T`, and the homologies of the full `H₀(t)`, `H₁(t)` do not change. It is not stated that the two terms are equal.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat NNReal
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. Weights of the joins -/

/-- The words of length `r` on the class `x`, without the words of length `3` on the class of constant spheres. -/
def noConstSphere (x : BClass H) (r : ℕ) : Prop := (x.withMarks r).inv ≠ sphereInv

section Weights

variable [T2Space Q] [CompactSpace Q] {hN : H.IsNondegenerate} {par : orbits H → ZMod 2} {τ : Type*} {odd : τ → Prop}

/-- The class which is left out has no ends. -/
theorem noConstSphere_ends (I : ClassIntegrals hN par odd ℝ) (x : BClass H) (r : ℕ) (h : ¬ noConstSphere x r) : I.toPieces.N x = [] ∧ I.toPieces.P x = [] := by
  have h1 : (x.withMarks r).inv = sphereInv := not_not.1 h
  have h0 : I.L 0 = [] := by
    have h3 : AllGood (0 : Multiset (OrbitsStar H)) := fun o ho => absurd ho (Multiset.notMem_zero o)
    exact List.map_eq_nil_iff.1 ((Multiset.coe_eq_zero _).1 (I.coe_L 0 h3))
  have hN0 : x.1.2.2.1 = 0 := congrArg (fun t : Invariants H => t.2.1) h1
  have hP0 : x.1.2.2.2 = 0 := congrArg (fun t : Invariants H => t.2.2) h1
  exact ⟨(congrArg I.L hN0).trans h0, (congrArg I.L hP0).trans h0⟩

theorem ClassIntegrals.length_L (I : ClassIntegrals hN par odd ℝ) {s : Multiset (OrbitsStar H)} (hs : AllGood s) : (I.L s).length = Multiset.card s := by
  conv_rhs => rw [← I.coe_L s hs]
  rw [Multiset.coe_card, List.length_map]

/-- The exponent of `ħ` and the Euler characteristic of a connected curve. -/
theorem curve_nu (I : ClassIntegrals hN par odd ℝ) {x : BClass H} (hx : x.IsConn) (g1 : AllGood x.1.2.2.1) (g2 : AllGood x.1.2.2.2) : 2 * (x.1.1.sum - 1) + (I.LN x).length + (I.LP x).length = (0 : ℤ) - x.inv.1.2.1 := by
  have h1 : x.inv.1.2.1 = (x.1.1.map fun g => 2 - 2 * g).sum - Multiset.card x.1.2.2.1 - Multiset.card x.1.2.2.2 := rfl
  have h2 : Multiset.card x.1.1 = 1 := hx
  rw [h1, sum_map_euler, h2, I.length_L g1, I.length_L g2]
  push_cast; ring

/-- The exponent of `ħ` and the Euler characteristic of a block. -/
theorem block_nu (I : ClassIntegrals hN par odd ℝ) {y : BClass H} (g1 : AllGood y.1.2.2.1) (g2 : AllGood y.1.2.2.2) : 2 * y.hOff + (I.LN y).length + (I.LP y).length = (2 : ℤ) - y.inv.1.2.1 := by
  have h1 : y.inv.1.2.1 = (y.1.1.map fun g => 2 - 2 * g).sum - Multiset.card y.1.2.2.1 - Multiset.card y.1.2.2.2 := rfl
  rw [h1, sum_map_euler, I.length_L g1, I.length_L g2, BClass.hOff]
  ring

/-- If an odd orbit occurs twice at the ends of one sign of the type `m`, there are no joins of this type. -/
theorem joinSum_eq_zero {K : ℝ≥0} {X Y : Type*} {a b : ZMod 2} (F : Weyl.MarkedFam (vars hN par) K odd ℝ a X) (G : Weyl.MarkedFam (vars hN par) K odd ℝ b Y) {m : Weyl.Mon (Good H)} (hr : ¬ (⟨m.q, m.p, 0, 0⟩ : Weyl.Mon (Good H)).IsReduced (vars hN par)) (x : X × Y) : F.joinSum G m x = 0 := by
  classical
  refine Finset.sum_eq_zero fun M hM => ?_
  have h1 := (Finset.mem_filter.1 hM).2
  refine mul_eq_zero_of_right _ (by_contra fun h3 => hr ?_)
  subst h1
  exact ClassIntegrals.endSign_ne_zero.1 h3

end Weights

/-! ## 2. The hypothesis on the products -/

variable [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0}

/-- **Orientations for the lists `L` exist** over all classes with good ends. -/
theorem PerturbationOver.exists_listOrientations (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (L : Multiset (OrbitsStar H) → List (Good H)) :
    Nonempty (ClassOrientations R 𝒰 hn hR 𝔉 L) := by
  classical
  have key : ∀ (a : BClass H) (m : ℕ), ∃ o : PtOrientation R hn hR, GoodEnds 𝔉.orbPar a.1.2.2.1 → GoodEnds 𝔉.orbPar a.1.2.2.2 → IsOrOver (indexClassPart R 𝒰 a m) o ∧
      IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 a m) ((L a.1.2.2.1).map fun g => some g.1) ((L a.1.2.2.2).map fun g => some g.1) o := fun a m => by
    by_cases hg : GoodEnds 𝔉.orbPar a.1.2.2.1 ∧ GoodEnds 𝔉.orbPar a.1.2.2.2
    · obtain ⟨o, h1, h2⟩ := h.exists_orientation_lists hn hR 𝔉 a m hg.1 hg.2 ((L a.1.2.2.1).map fun g => some g.1) ((L a.1.2.2.2).map fun g => some g.1)
      exact ⟨o, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨fun y hy => (orxLocEquiv (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) y hy).symm (exists_two_orxLoc (isTameFredholm_rep hn hR).2 hy).choose, fun h1 h2 => absurd ⟨h1, h2⟩ hg⟩
  choose o ho using key
  exact ⟨⟨o, fun a m h1 h2 => (ho a m h1 h2).1, fun a m h1 h2 => (ho a m h1 h2).2⟩⟩

namespace SpherePerturbation

variable (h : SpherePerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) (hΘ₁ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i + primD (β i)))
  {k : ℕ} (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η) (hk : Odd k)
  (L : Multiset (OrbitsStar H) → List (Good H)) (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (hN : H.IsNondegenerate)

/-- **The product formulas near the pairs of a curve and a block**, for all invariants of the joined buildings with good ends and all words with one letter for each marked point off the sphere, and for all orientations for the lists `L`. -/
def HasLocalBlockProducts : Prop := ∀ (I : ClassIntegrals hN 𝔉.orbPar (fun i => Odd (d i)) ℝ) (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 I.L) (𝒪₀ : ClassOrientations R 𝒰₀ hn hR 𝔉 I.L) (𝒪₁ : ClassOrientations R 𝒰₁ hn hR 𝔉 I.L)
  (i : Invariants H) (w : List τ), GoodEnds 𝔉.orbPar i.2.1 → GoodEnds 𝔉.orbPar i.2.2 → i.1.2.2 = w.length + 3 → ∀ a a',
    UpperLocalProduct h h₀ I 𝒪 𝒪₀ hρ Θ β hΘ hβ η hη hk.pos i w a a' ∧ LowerLocalProduct h h₁ I 𝒪 𝒪₁ hρ Θ β hΘ hβ hΘ₁ η hη hk.pos i w a a'

/-! ## 3. The identity with one block -/

/-- The integrals over the classes are the total values of the measures. -/
theorem _root_.SFT.classIntegrals_c_eq_total {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (h : ConsistentPerturbation R 𝒰 Λ) (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L) (a : BClass H) (w : List τ) : (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).c a w = classMeasure h 𝒪 Θ hΘ a w univ := by
  rw [h.classIntegrals_c hn hR 𝔉 L hL hN Θ hΘ a w (𝒪.isOr a _) (𝒪.lists a _)]
  by_cases ha : IsFloorClass 𝔉.orbPar a w.length
  · rw [classMeasure, dif_pos ha, h.partMeasure_univ]; exact dif_pos ha
  · rw [classMeasure, dif_neg ha]; exact dif_neg ha

variable (κ : ℝ) {K : ℝ≥0} (hK : ∀ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic → |totalPeriod γ.inv.2.2 - totalPeriod γ.inv.2.1| ≤ K * γ.inv.1.1)
  (hS₀ : (h₀.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).toPieces.PeriodBound K) (hS₁ : (h₁.classIntegrals hn hR 𝔉 L hL hN (fun i => Θ i + primD (β i)) hΘ₁).toPieces.PeriodBound K)

/-- **`BlockBoundaryT` for the integrals of closed forms**: the sum over the pairs (curve for `Λ₀` with the forms `Θ` below, block above) is equal to the sum over the pairs (block below, curve for `Λ₁` with the forms `Θ + dβ` above), for each type of the free ends and each word.
The constant spheres with three marked points are left out of the two families of curves (`noConstSphere`). A block has no connected part of this kind either, since a building `b ⊔ c` has exactly one constant sphere with three marked points. -/
theorem blockBoundaryT (hcΘ : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) (hcη : ManifoldForm.extDeriv η = 0) (hloc : h.HasLocalBlockProducts h₀ h₁ hn hR 𝔉 hρ Θ β hΘ hβ hΘ₁ η hη hk hN) :
    Weyl.BlockBoundaryT (((h₀.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).toPieces.select noConstSphere).toFam (hS₀.select _)) (h.blockFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL κ hk hN hK)
      (((h₁.classIntegrals hn hR 𝔉 L hL hN (fun i => Θ i + primD (β i)) hΘ₁).toPieces.select noConstSphere).toFam (hS₁.select _)) := by
  classical
  intro m w hw
  set I := h₀.classIntegrals hn hR 𝔉 L hL hN Θ hΘ with hI
  set I₁ := h₁.classIntegrals hn hR 𝔉 L hL hN (fun i => Θ i + primD (β i)) hΘ₁ with hI₁
  set F := (I.toPieces.select noConstSphere).toFam (hS₀.select _) with hF
  set F' := (I₁.toPieces.select noConstSphere).toFam (hS₁.select _) with hF'
  set G := h.blockFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL κ hk hN hK with hG
  by_cases hr : (⟨m.q, m.p, 0, 0⟩ : Weyl.Mon (Good H)).IsReduced (vars hN 𝔉.orbPar)
  swap
  · rw [finsum_eq_zero_of_forall_eq_zero fun x => by rw [joinSum_eq_zero F G hr, Rat.cast_zero, mul_zero], finsum_eq_zero_of_forall_eq_zero fun x => by rw [joinSum_eq_zero G F' hr, Rat.cast_zero, mul_zero]]
  obtain ⟨𝒪⟩ := h.over.exists_listOrientations hn hR 𝔉 L
  obtain ⟨𝒪₀⟩ := h₀.over.exists_listOrientations hn hR 𝔉 L
  obtain ⟨𝒪₁⟩ := h₁.over.exists_listOrientations hn hR 𝔉 L
  let i : Invariants H := typeInv m (w.length + 3)
  have i1 : GoodEnds 𝔉.orbPar i.2.1 := ClassIntegrals.goodEnds_of (hN := hN) fun g hg => (hr g hg).1
  have i2 : GoodEnds 𝔉.orbPar i.2.2 := ClassIntegrals.goodEnds_of (hN := hN) fun g hg => (hr g hg).2
  have key := h.blockFaceIdentity h₀ h₁ I 𝒪 𝒪₀ 𝒪₁ hρ Θ β hΘ hβ hΘ₁ η hη hk.pos i w i1 i2 hcΘ hcη (fun a a' => (hloc I 𝒪 𝒪₀ 𝒪₁ i w i1 i2 rfl a a').1) fun a a' => (hloc I 𝒪 𝒪₀ 𝒪₁ i w i1 i2 rfl a a').2
  -- the integrals of the curves and of the blocks
  let C₀ : BClass H → List τ → ℝ := fun a u => if a.inv = sphereInv then 0 else classMeasure h₀ 𝒪₀ Θ hΘ a u univ
  let C₁ : BClass H → List τ → ℝ := fun a u => if a.inv = sphereInv then 0 else classMeasure h₁ 𝒪₁ (fun i => Θ i + primD (β i)) hΘ₁ a u univ
  let D : BClass H → List τ → ℝ := fun a u => blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη a u univ
  have c₀ : ∀ a u, C₀ a u = if a.inv = sphereInv then 0 else I.c a u := fun a u => by rw [classIntegrals_c_eq_total hn hR 𝔉 Θ hΘ L hL hN h₀ 𝒪₀]
  have c₁ : ∀ a u, C₁ a u = if a.inv = sphereInv then 0 else I₁.c a u := fun a u => by rw [classIntegrals_c_eq_total hn hR 𝔉 (fun i => Θ i + primD (β i)) hΘ₁ L hL hN h₁ 𝒪₁]
  have curve : ∀ (I' : ClassIntegrals hN 𝔉.orbPar (fun i => Odd (d i)) ℝ) (C' : BClass H → List τ → ℝ), (∀ a u, C' a u = if a.inv = sphereInv then 0 else I'.c a u) → (∀ x u, (I'.toPieces.select noConstSphere).c x u ≠ 0 → x.1.2.1 = 0 ∧ x.IsConn ∧ AllGood x.1.2.2.1 ∧ AllGood x.1.2.2.2) ∧
      (∀ x u, x.1.2.1 = 0 → (I'.toPieces.select noConstSphere).c x u = C' (x.withMarks (u.length + 0)) u) ∧ ∀ x u, C' x u ≠ 0 → x.1.2.1 = u.length + 0 := fun I' C' hC' => by
    refine ⟨fun x u hx => ?_, fun x u hx => ?_, fun x u hx => ?_⟩
    · obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 (I'.toPieces.select_ne hx).2
      exact ⟨h1, (I'.supp _ _ h2).1, (I'.supp _ _ h2).2.2⟩
    · rw [hC']
      change (if noConstSphere x u.length then (if x.1.2.1 = 0 then I'.c (x.withMarks u.length) u else 0) else 0) = if (x.withMarks u.length).inv = sphereInv then 0 else I'.c (x.withMarks u.length) u
      rw [if_pos hx]
      by_cases h1 : (x.withMarks u.length).inv = sphereInv
      · rw [if_pos h1, if_neg fun h2 : noConstSphere x u.length => h2 h1]
      · rw [if_neg h1, if_pos (show noConstSphere x u.length from h1)]
    · rw [hC'] at hx
      exact (I'.supp _ _ (ite_ne_left_iff.1 hx).2.symm).2.1
  obtain ⟨p1, p2, p3⟩ := curve I C₀ c₀
  obtain ⟨q1, q2, q3⟩ := curve I₁ C₁ c₁
  have g1 : ∀ y u, G.c y u ≠ 0 → y.1.2.1 = 3 ∧ AllGood y.1.2.2.1 ∧ AllGood y.1.2.2.2 := fun y u hy => by
    obtain ⟨h1, h2, -⟩ := h.exists_of_blockCoeff_ne hn hR 𝔉 hρ Θ β hΘ hβ η hη L κ hy
    exact ⟨h1, h2.goodN.1, h2.goodP.1⟩
  have g2 : ∀ y u, y.1.2.1 = 3 → G.c y u = D (y.withMarks (u.length + 3)) u / κ := fun y u hy =>
    (h.blockCoeff_eq hn hR 𝔉 hρ Θ β hΘ hβ η hη L κ hy).trans (congrArg (· / κ) (blockIntegral_eq_blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη hL _ u))
  have g3 : ∀ y u, D y u / κ ≠ 0 → y.1.2.1 = u.length + 3 := fun y u hy => by
    have h1 := (div_ne_zero_iff.1 hy).1
    change blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη y u univ ≠ 0 at h1
    rw [← blockIntegral_eq_blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη hL] at h1
    obtain ⟨-, α, rfl, -, -, -, h2⟩ := h.over.exists_solution_of_blockIntegral hn hR 𝔉 hρ Θ β hΘ hβ η hη h1
    exact (cls_marks α).trans h2
  have hd := formPar_odd' d
  -- the two sums over the pairs of classes with all marked points
  have hlow : ∑ᶠ x : BClass H × BClass H, Weyl.lowerInt F G w x * (F.joinSum G m x : ℝ) = κ⁻¹ * ∑ᶠ p : BClass H × BClass H, (joinWeight I i p.1 p.2 : ℝ) * splitSum w (upperCoeff d k w) (C₀ p.1) (D p.2) := by
    have h1 : ∀ x, Weyl.lowerInt F G w x = F.floorSum G w x := fun x => by unfold Weyl.MarkedFam.floorSum Weyl.lowerInt; simp only [one_mul, zero_add]
    simp only [h1]
    rw [finsum_floorSum_eq hd F G m w (r₀ := 0) (s₀ := 3) (C := C₀) (D := fun a u => D a u / κ) (fun x u hx => (p1 x u hx).1) p2 p3 (fun y u hy => (g1 y u hy).1) g2 g3 (joinWeight I i) fun x y u u' hl hx hy => ?_, ← smul_eq_mul, smul_finsum]
    · refine finsum_congr fun p => ?_
      rw [splitSum, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [upperCoeff_of_odd d hk, one_mul, zero_add, Weyl.χ_add, Weyl.wpar_eq_wordDeg hd, Weyl.χ_natCast, Weyl.χ_natCast]
      push_cast; ring
    · obtain ⟨-, x1, x2, x3⟩ := p1 x u hx
      obtain ⟨-, y2, y3⟩ := g1 y u' hy
      have hi := fun M : Weyl.PMatch (I.LP x) (I.LN y) => joinInv_iff I (r := u.length + 0) (s := u'.length + 3) M m (curve_nu I x1 x2 x3) (block_nu I y2 y3) (by norm_num)
      rw [show u.length + 0 + (u'.length + 3) = w.length + 3 by omega] at hi
      exact sum_filter_congr (fun M => (hi M).symm) fun M hM => by
        have h2 := (hi M).1 hM
        change F.joinMon G x y M = m at h2
        subst h2; rfl
  have hupp : ∑ᶠ x : BClass H × BClass H, Weyl.upperInt G F' w x * (G.joinSum F' m x : ℝ) = -(κ⁻¹) * ∑ᶠ p : BClass H × BClass H, (joinWeight I i p.1 p.2 : ℝ) * splitSum w (lowerCoeff d k w) (D p.1) (C₁ p.2) := by
    have h1 : ∀ x, Weyl.upperInt G F' w x = G.floorSum F' w x := fun x => by unfold Weyl.MarkedFam.floorSum Weyl.upperInt; simp only [zero_mul, add_zero]
    simp only [h1]
    rw [finsum_floorSum_eq hd G F' m w (r₀ := 3) (s₀ := 0) (C := fun a u => D a u / κ) (D := C₁) (fun y u hy => (g1 y u hy).1) g2 g3 (fun x u hx => (q1 x u hx).1) q2 q3 (joinWeight I i) fun x y u u' hl hx hy => ?_, ← smul_eq_mul, smul_finsum]
    · refine finsum_congr fun p => ?_
      rw [splitSum, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [lowerCoeff_of_odd d hk, zero_mul, add_zero, Weyl.χ_natCast]
      push_cast; ring
    · obtain ⟨-, y1, y2, y3⟩ := q1 y u' hy
      obtain ⟨-, x2, x3⟩ := g1 x u hx
      have hi := fun M : Weyl.PMatch (I.LP x) (I.LN y) => joinInv_iff I (r := u.length + 3) (s := u'.length + 0) M m (block_nu I x2 x3) (curve_nu I y1 y2 y3) (by norm_num)
      rw [show u.length + 3 + (u'.length + 0) = w.length + 3 by omega] at hi
      exact sum_filter_congr (fun M => (hi M).symm) fun M hM => by
        have h2 := (hi M).1 hM
        change G.joinMon F' x y M = m at h2
        subst h2; rfl
  have key' : (∑ᶠ p : BClass H × BClass H, (joinWeight I i p.1 p.2 : ℝ) * splitSum w (upperCoeff d k w) (C₀ p.1) (D p.2)) + ∑ᶠ p : BClass H × BClass H, (joinWeight I i p.1 p.2 : ℝ) * splitSum w (lowerCoeff d k w) (D p.1) (C₁ p.2) = 0 := key
  rw [hlow, hupp]
  linear_combination κ⁻¹ * key'

end SpherePerturbation

end SFT
