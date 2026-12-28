import SFT.MarkedInvariance.UnionClassSums
import SFT.MarkedInvariance.BlockEmpty

/-!
# The product formula for unions of blocks, from the formula for each class

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3.

The families `connFam` (blocks with one component) and `blockFam` (all blocks) have the coefficients `κ⁻¹ μ_y^w`, where `y` is a class with the three marked points of the sphere, and `μ_y^w` the integral over the solutions of the class `y` with `|w|` further marked points.

* `SpherePerturbation.blockMeasure_ne`: an integral which is not `0` belongs to a class with good ends, `|w| + 3` marked points, and a piece of genus `0`.
* `SpherePerturbation.unionInt_eq`: the sum over the splittings of a word is the sum over the distributions of the marked points on the two classes.
* **`SpherePerturbation.unionIdentity_of_classFormula`**: `UnionClassFormula`, the formula for each class, gives the product formula `UnionIdentity` for the two families, if `κ ≠ 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat NNReal
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q] [CompactSpace Q]
  {J : H.CompatibleJ} [HasProperEmbedding E Q] {δ : WeightSequence J} {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0}

/-- A building with a marked sphere has a piece of genus `0`. -/
theorem Building.IsMarked.zero_mem_genera {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) : (0 : ℤ) ∈ α.cls.1.1 :=
  Building.mem_genera.2 ⟨sphereIdx h, by rw [arithGenus_piece, connInv_sphereIdx]; simp [connGenus, sphereInv]⟩

theorem BClass.card_join {a b' : BClass H} (h : (0 : ℤ) ∈ a.1.1) : Multiset.card (BClass.join a b').1.1 + 1 = Multiset.card a.1.1 + Multiset.card b'.1.1 := by
  have h1 : (0 : ℤ) ∈ a.1.1 + b'.1.1 := Multiset.mem_add.2 (.inl h)
  have h2 := Multiset.card_erase_add_one h1
  rwa [Multiset.card_add] at h2

/-- The distribution of `r` marked points on two classes: `m` on the first and `r - m` on the second. -/
def liftMarks (r m : ℕ) (p : BClass H × BClass H) : BClass H × BClass H := (p.1.withMarks (m + 3), p.2.withMarks (r - m + 3))

namespace SpherePerturbation

variable (h : SpherePerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) {k : ℕ} (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η)
  {L : Multiset (OrbitsStar H) → List (Good H)} (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s)
  (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L) (hk : Odd k) (hN : H.IsNondegenerate) {K : ℝ≥0} (hK : ∀ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic → |totalPeriod γ.inv.2.2 - totalPeriod γ.inv.2.1| ≤ K * γ.inv.1.1)

include hL in
/-- **An integral which is not `0`** belongs to a class with good ends, `|w| + 3` marked points and a piece of genus `0`. -/
theorem blockMeasure_ne {a : BClass H} {w : List τ} (hv : blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη a w univ ≠ 0) : a.EndsOK 𝔉.orbPar ∧ a.1.2.1 = w.length + 3 ∧ (0 : ℤ) ∈ a.1.1 := by
  rw [← blockIntegral_eq_blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη hL] at hv
  obtain ⟨h1, α, rfl, h3, -, -, h6⟩ := h.over.exists_solution_of_blockIntegral hn hR 𝔉 hρ Θ β hΘ hβ η hη hv
  exact ⟨⟨h1.goodN, h1.goodP⟩, h6, (h.isMarked h3).zero_mem_genera⟩

include hL in
/-- The coefficients of the family of all blocks. -/
theorem blockCoeff_eq_measure (κ : ℝ) {y : BClass H} (hy : y.1.2.1 = 3) (w : List τ) :
    h.blockCoeff hn hR 𝔉 hρ Θ β hΘ hβ η hη L κ y w = blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη (y.withMarks (w.length + 3)) w univ / κ := by
  rw [h.blockCoeff_eq hn hR 𝔉 hρ Θ β hΘ hβ η hη L κ hy, ← blockIntegral_eq_blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη hL]; rfl

include hL in
theorem kappa_eq_measure : h.kappa hn hR 𝔉 hρ Θ β hΘ hβ η hη = blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη blockSphereCls [] univ := by
  have h0 : L 0 = [] := by
    have h1 := hL 0 fun o ho => absurd ho (Multiset.notMem_zero o)
    exact List.map_eq_nil_iff.1 ((Multiset.coe_eq_zero _).1 h1)
  rw [← blockIntegral_eq_blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη hL]
  change _ = h.over.blockIntegral hn hR 𝔉 hρ Θ β hΘ hβ η hη blockSphereCls ((L 0).map fun g => some g.1) ((L 0).map fun g => some g.1) []
  rw [h0]; rfl

/-- The sum over the splittings of the word `w`, for two classes. -/
def pairSum (w : List τ) (p : BClass H × BClass H) : ℝ := ∑ S : Finset (Fin w.length), (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) *
  (blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη p.1 (Weyl.restrictWord w S) univ * blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη p.2 (Weyl.restrictWord w Sᶜ) univ)

variable [Finite τ] (κ : ℝ)

include hL 𝒪 in
/-- If `unionInt` is not `0`, both classes have good ends, three marked points and a piece of genus `0`, and the first one has one component beside the sphere. -/
theorem unionInt_supp {w : List τ} {x y : BClass H} (hu : Weyl.unionInt (h.connFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL κ hk hN hK) (h.blockFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL κ hk hN hK) w (x, y) ≠ 0) :
    x.partsOff = 1 ∧ (x.EndsOK 𝔉.orbPar ∧ x.1.2.1 = 3 ∧ (0 : ℤ) ∈ x.1.1) ∧ y.EndsOK 𝔉.orbPar ∧ y.1.2.1 = 3 ∧ (0 : ℤ) ∈ y.1.1 := by
  obtain ⟨w', w'', h1, h2⟩ := Weyl.unionInt_ne hu
  obtain ⟨hx, h1⟩ := (@ite_ne_right_iff _ _ (Classical.propDecidable _) _ _).1 h1
  have key : ∀ {z : BClass H} {w : List τ}, h.blockCoeff hn hR 𝔉 hρ Θ β hΘ hβ η hη L κ z w ≠ 0 → z.EndsOK 𝔉.orbPar ∧ z.1.2.1 = 3 ∧ (0 : ℤ) ∈ z.1.1 := fun {z w} hz => by
    have h3 := (ite_ne_right_iff.1 hz).1
    rw [h.blockCoeff_eq_measure hn hR 𝔉 hρ Θ β hΘ hβ η hη hL 𝒪 κ h3] at hz
    obtain ⟨h4, -, h5⟩ := h.blockMeasure_ne hn hR 𝔉 hρ Θ β hΘ hβ η hη hL 𝒪 (div_ne_zero_iff.1 hz).1
    exact ⟨h4, h3, h5⟩
  exact ⟨hx, key h1, key h2⟩

include hL in
/-- **The sum over the splittings of a word** is the sum over the distributions of the marked points. -/
theorem unionInt_eq (hκ : κ ≠ 0) (w : List τ) {p : BClass H × BClass H} (h1 : p.1.partsOff = 1) (h2 : p.1.1.2.1 = 3) (h3 : p.2.1.2.1 = 3) :
    κ * (κ * Weyl.unionInt (h.connFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL κ hk hN hK) (h.blockFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL κ hk hN hK) w p) =
      ∑ m ∈ Finset.range (w.length + 1), h.pairSum hn hR 𝔉 hρ Θ β hΘ hβ η hη 𝒪 w (liftMarks w.length m p) := by
  unfold pairSum
  rw [Finset.sum_comm]
  have e1 : Weyl.unionInt (h.connFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL κ hk hN hK) (h.blockFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL κ hk hN hK) w p =
      ∑ S : Finset (Fin w.length), (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) * (blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη (p.1.withMarks ((Weyl.restrictWord w S).length + 3)) (Weyl.restrictWord w S) univ / κ *
        (blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη (p.2.withMarks ((Weyl.restrictWord w Sᶜ).length + 3)) (Weyl.restrictWord w Sᶜ) univ / κ)) := by
    refine (Weyl.sum_splits_finset (d := d) (formPar_odd' d) w fun s t e => ((Weyl.χ e : ℚ) : ℝ) * (h.connFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL κ hk hN hK).c p.1 s * (h.blockFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL κ hk hN hK).c p.2 t).trans (Finset.sum_congr rfl fun S _ => ?_)
    rw [show (h.connFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL κ hk hN hK).c p.1 (Weyl.restrictWord w S) = h.blockCoeff hn hR 𝔉 hρ Θ β hΘ hβ η hη L κ p.1 (Weyl.restrictWord w S) from if_pos h1,
      show (h.blockFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL κ hk hN hK).c p.2 (Weyl.restrictWord w Sᶜ) = h.blockCoeff hn hR 𝔉 hρ Θ β hΘ hβ η hη L κ p.2 (Weyl.restrictWord w Sᶜ) from rfl,
      h.blockCoeff_eq_measure hn hR 𝔉 hρ Θ β hΘ hβ η hη hL 𝒪 κ h2, h.blockCoeff_eq_measure hn hR 𝔉 hρ Θ β hΘ hβ η hη hL 𝒪 κ h3, Weyl.χ_natCast]
    push_cast; ring
  rw [e1, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hS : S.card ≤ w.length := (Finset.card_le_univ S).trans_eq (Fintype.card_fin _)
  have hSc : (Weyl.restrictWord w Sᶜ).length = w.length - S.card := by rw [Weyl.length_restrictWord, Finset.card_compl, Fintype.card_fin]
  rw [Finset.sum_eq_single S.card (fun m _ hm => ?_) fun hm => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hS)) hm]
  · rw [hSc, Weyl.length_restrictWord]
    change _ = (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) * (blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη (p.1.withMarks (S.card + 3)) (Weyl.restrictWord w S) univ * blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη (p.2.withMarks (w.length - S.card + 3)) (Weyl.restrictWord w Sᶜ) univ)
    field_simp
  · have h0 : blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη (liftMarks w.length m p).1 (Weyl.restrictWord w S) univ = 0 := by
      by_contra hc
      have h4 : m + 3 = (Weyl.restrictWord w S).length + 3 := (h.blockMeasure_ne hn hR 𝔉 hρ Θ β hΘ hβ η hη hL 𝒪 hc).2.1
      rw [Weyl.length_restrictWord] at h4
      exact hm (by omega)
    rw [h0, zero_mul, mul_zero]

include hL in
set_option maxHeartbeats 1600000 in
-- the finite sums over the pairs of classes are compared in one step
/-- **The product formula for unions of blocks, from the formula for each class**, if `κ ≠ 0`. -/
theorem unionIdentity_of_classFormula (hP : UnionPerturbation 𝒰 Λ) (hκ : h.kappa hn hR 𝔉 hρ Θ β hΘ hβ η hη ≠ 0) (hF : UnionClassFormula h.over hN 𝒪 hρ Θ β hΘ hβ η hη) :
    Weyl.UnionIdentity (h.connFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL (h.kappa hn hR 𝔉 hρ Θ β hΘ hβ η hη) hk hN hK) (h.blockFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL (h.kappa hn hR 𝔉 hρ Θ β hΘ hβ η hη) hk hN hK) BClass.partsOff := by
  classical
  have hκe := h.kappa_eq_measure hn hR 𝔉 hρ Θ β hΘ hβ η hη hL 𝒪
  set κ := h.kappa hn hR 𝔉 hρ Θ β hΘ hβ η hη
  set F := h.connFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL κ hk hN hK with hFdef
  set G := h.blockFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL κ hk hN hK with hGdef
  let s : BClass H → BClass H → ℚ := fun x y => unionListSign hN 𝔉.orbPar L x y (BClass.join x y)
  have supp : ∀ {w : List τ} {x y : BClass H}, Weyl.unionInt F G w (x, y) ≠ 0 → x.partsOff = 1 ∧ (x.EndsOK 𝔉.orbPar ∧ x.1.2.1 = 3 ∧ (0 : ℤ) ∈ x.1.1) ∧ y.EndsOK 𝔉.orbPar ∧ y.1.2.1 = 3 ∧ (0 : ℤ) ∈ y.1.1 :=
    fun hu => h.unionInt_supp hn hR 𝔉 hρ Θ β hΘ hβ η hη hL 𝒪 hk hN hK κ hu
  have coef : ∀ (w : List τ) (x y : BClass H), Weyl.unionInt F G w (x, y) ≠ 0 → ∀ m, F.unionCoef G m (x, y) = s x y * G.endCoef m (BClass.join x y) := fun w x y hu m => by
    obtain ⟨-, ⟨gx, -, zx⟩, gy, -, zy⟩ := supp hu
    refine unionCoef_eq_listSign hN 𝔉.orbPar hL (F := F) (G := G) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨gx.1.1, gx.2.1⟩ ⟨gy.1.1, gy.2.1⟩ rfl rfl ?_ rfl m
    change (BClass.join x y).hOff = x.hOff + y.hOff
    have h1 := BClass.card_join (b' := y) zx
    unfold BClass.hOff
    rw [BClass.sum_join]
    omega
  refine Weyl.unionIdentity_of_count (join := BClass.join) (s := s) (fun w x y hu => ?_) coef fun j y w hy hw hm => ?_
  · obtain ⟨h1, ⟨-, -, zx⟩, -, -, zy⟩ := supp hu
    have h2 := BClass.card_join (b' := y) zx
    have h3 : 0 < Multiset.card y.1.1 := Multiset.card_pos_iff_exists_mem.2 ⟨_, zy⟩
    change Multiset.card _ - 1 = Multiset.card y.1.1 - 1 + 1
    change Multiset.card x.1.1 - 1 = 1 at h1
    omega
  obtain ⟨m₀, hm₀⟩ := hm
  by_cases hY : AllGood y.1.2.2.1 ∧ AllGood y.1.2.2.2 ∧ y.1.2.1 = 3
  swap
  · have h0 : G.c y w = 0 := by
      by_contra hc
      obtain ⟨h1, h2, -⟩ := h.exists_of_blockCoeff_ne hn hR 𝔉 hρ Θ β hΘ hβ η hη L κ hc
      exact hY ⟨h2.goodN.1, h2.goodP.1, h1⟩
    rw [h0, mul_zero]
    refine ((finsum_congr (g := fun _ => (0 : ℝ)) fun p => ?_).trans finsum_zero).symm
    · by_cases hp : BClass.join p.1 p.2 = y
      · refine (if_pos hp).trans ?_
        by_cases hu : Weyl.unionInt F G w p = 0
        · rw [hu, mul_zero]
        · obtain ⟨-, ⟨gx, mx, -⟩, gy, my, -⟩ := supp (x := p.1) (y := p.2) hu
          refine absurd ⟨?_, ?_, ?_⟩ hY
          · rw [← hp]; exact fun o ho => (Multiset.mem_add.1 ho).elim (gy.1.1 o) (gx.1.1 o)
          · rw [← hp]; exact fun o ho => (Multiset.mem_add.1 ho).elim (gy.2.1 o) (gx.2.1 o)
          · rw [← hp]; change p.1.1.2.1 + p.2.1.2.1 - 3 = 3; omega
      · exact if_neg hp
  obtain ⟨y1, y2, y3⟩ := hY
  -- the ends of `y` are good
  have hred : (⟨Weyl.cnt (L y.1.2.2.1), Weyl.cnt (L y.1.2.2.2), 0, 0⟩ : Weyl.Mon (Good H)).IsReduced (vars hN 𝔉.orbPar) := by
    unfold Weyl.MarkedFam.endCoef at hm₀
    rw [Weyl.wordT_apply] at hm₀
    exact (ite_ne_right_iff.1 hm₀).1.2
  have hE : y.EndsOK 𝔉.orbPar := ⟨goodEnds_of_isReduced 𝔉.orbPar hL y1 fun g hg => (hred g hg).1, goodEnds_of_isReduced 𝔉.orbPar hL y2 fun g hg => (hred g hg).2⟩
  let b : BClass H := y.withMarks (w.length + 3)
  let t : BClass H × BClass H → ℝ := fun p => @ite ℝ (BClass.join p.1 p.2 = y) (Classical.propDecidable _) ((s p.1 p.2 : ℝ) * Weyl.unionInt F G w p) 0
  have hfin : (support t).Finite := (F.finite_union G m₀ hw).subset fun p hp => by
    obtain ⟨h1, h2⟩ := (@ite_ne_right_iff _ _ (Classical.propDecidable _) _ _).1 hp
    have h3 := right_ne_zero_of_mul h2
    refine mul_ne_zero h3 (Rat.cast_ne_zero.2 ?_)
    rw [coef w p.1 p.2 h3, h1]
    exact mul_ne_zero (Rat.cast_ne_zero.1 (left_ne_zero_of_mul h2)) hm₀
  let Φ : BClass H × BClass H → BClass H × BClass H := fun p => (p.1.withMarks 3, p.2.withMarks 3)
  let T : Finset (BClass H × BClass H) := hfin.toFinset ∪ ((h.finite_partClasses hn hN hP b).image Φ).toFinset
  have hT : ∀ p ∈ T, BClass.join p.1 p.2 = y ∧ p.1.partsOff = 1 ∧ p.1.1.2.1 = 3 ∧ p.2.1.2.1 = 3 := fun p hp => by
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨h1, h2⟩ := (@ite_ne_right_iff _ _ (Classical.propDecidable _) _ _).1 (hfin.mem_toFinset.1 hp)
      obtain ⟨h3, ⟨-, h4, -⟩, -, h5, -⟩ := supp (x := p.1) (y := p.2) (right_ne_zero_of_mul h2)
      exact ⟨h1, h3, h4, h5⟩
    · obtain ⟨_, ⟨γ, hm, ht, i, hi, -, hb, rfl⟩, rfl⟩ := (Set.Finite.mem_toFinset _).1 hp
      refine ⟨?_, partsOff_comp_cls hm ht i hi, rfl, rfl⟩
      have h1 := (cls_eq_join hm ht i hi).symm.trans hb
      have h2 := congrArg (fun a : BClass H => a.withMarks 3) h1
      refine h2.trans ?_
      exact (congrArg y.withMarks y3).symm
  let P : Finset (BClass H × BClass H) := (T ×ˢ Finset.range (w.length + 1)).image fun q => liftMarks w.length q.2 q.1
  have hinj : InjOn (fun q : (BClass H × BClass H) × ℕ => liftMarks w.length q.2 q.1) (T ×ˢ Finset.range (w.length + 1) : Finset _) := fun q hq q' hq' e => by
    obtain ⟨h1, -⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hq)
    obtain ⟨h1', -⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hq')
    obtain ⟨-, -, a1, a2⟩ := hT _ h1
    obtain ⟨-, -, a1', a2'⟩ := hT _ h1'
    have e1 : q.2 + 3 = q'.2 + 3 := congrArg (fun p : BClass H × BClass H => p.1.1.2.1) e
    have e4 : Φ (liftMarks w.length q.2 q.1) = Φ (liftMarks w.length q'.2 q'.1) := congrArg Φ e
    have e2 : Φ q.1 = Φ q'.1 := e4
    have e3 : ∀ p : BClass H × BClass H, p.1.1.2.1 = 3 → p.2.1.2.1 = 3 → Φ p = p := fun p h1 h2 => by
      exact Prod.ext (congrArg p.1.withMarks h1).symm (congrArg p.2.withMarks h2).symm
    rw [e3 _ a1 a2, e3 _ a1' a2'] at e2
    exact Prod.ext e2 (by omega)
  have hP1 : ∀ p ∈ P, p.1.partsOff = 1 ∧ BClass.join p.1 p.2 = b := fun p hp => by
    obtain ⟨⟨q, m⟩, hq, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
    obtain ⟨a1, a2, -, -⟩ := hT _ h1
    refine ⟨a2, ?_⟩
    have h3 : m + 3 + (w.length - m + 3) - 3 = w.length + 3 := by have := Finset.mem_range.1 h2; dsimp only at this; omega
    change ((((q.1.1.1 + q.2.1.1).erase 0, m + 3 + (w.length - m + 3) - 3, q.2.1.2.2.1 + q.1.1.2.2.1, q.2.1.2.2.2 + q.1.1.2.2.2), q.1.2 + q.2.2) : BClass H) = _
    rw [h3]
    exact congrArg (fun a : BClass H => a.withMarks (w.length + 3)) a1
  have hP2 : ∀ (γ : Building H 3 (δ.δ 0).δ) (hm : γ.IsMarked) (ht : γ.data.top = 0), IsSolutionFor 𝒰 Λ γ → γ.cls = b → ∀ (i : γ.dom.PieceIdx) (hi : i ≠ sphereIdx hm), ((comp hm ht i).cls, (rest hm ht i hi).cls) ∈ P := fun γ hm ht hγ hb i hi => by
    have h1 : ∀ {α : Building H 3 (δ.δ 0).δ}, α.IsMarked → 3 ≤ α.cls.1.2.1 := fun {α} hα => hα.marks.symm.le.trans (ncard_le_ncard (fun _ hx => hx.1) α.isBuilding.finite_mark)
    have h2 := h1 (comp_isMarked hm ht i)
    have h3 := h1 (rest_isMarked hm ht i hi)
    have h4 : (comp hm ht i).cls.1.2.1 + (rest hm ht i hi).cls.1.2.1 - 3 = w.length + 3 := congrArg (fun a : BClass H => a.1.2.1) ((cls_eq_join hm ht i hi).symm.trans hb)
    refine Finset.mem_image.2 ⟨(Φ ((comp hm ht i).cls, (rest hm ht i hi).cls), (comp hm ht i).cls.1.2.1 - 3), Finset.mem_product.2 ⟨Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 ⟨_, ⟨γ, hm, ht, i, hi, hγ, hb, rfl⟩, rfl⟩), Finset.mem_range.2 (by dsimp only; omega)⟩, ?_⟩
    refine Prod.ext ?_ ?_
    · change (comp hm ht i).cls.withMarks ((comp hm ht i).cls.1.2.1 - 3 + 3) = _
      rw [Nat.sub_add_cancel h2]; rfl
    · change (rest hm ht i hi).cls.withMarks (w.length - ((comp hm ht i).cls.1.2.1 - 3) + 3) = _
      rw [show w.length - ((comp hm ht i).cls.1.2.1 - 3) + 3 = (rest hm ht i hi).cls.1.2.1 by omega]; rfl
  have key := hF b hE w P hP1 hP2
  rw [← hκe] at key
  have e1 : (∑ p ∈ P, (unionListSign hN 𝔉.orbPar L p.1 p.2 b : ℝ) * h.pairSum hn hR 𝔉 hρ Θ β hΘ hβ η hη 𝒪 w p) = ∑ p ∈ T, κ * (κ * t p) := by
    rw [Finset.sum_image hinj, Finset.sum_product]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨a1, a2, a3, a4⟩ := hT p hp
    have e2 : ∀ m ∈ Finset.range (w.length + 1), (unionListSign hN 𝔉.orbPar L (liftMarks w.length m p).1 (liftMarks w.length m p).2 b : ℝ) * h.pairSum hn hR 𝔉 hρ Θ β hΘ hβ η hη 𝒪 w (liftMarks w.length m p) =
        (s p.1 p.2 : ℝ) * h.pairSum hn hR 𝔉 hρ Θ β hΘ hβ η hη 𝒪 w (liftMarks w.length m p) := fun m _ => by
      change (unionListSign hN 𝔉.orbPar L p.1 p.2 y : ℝ) * _ = (unionListSign hN 𝔉.orbPar L p.1 p.2 (BClass.join p.1 p.2) : ℝ) * _
      rw [a1]
    refine (Finset.sum_congr rfl e2).trans ?_
    rw [← Finset.mul_sum, ← h.unionInt_eq hn hR 𝔉 hρ Θ β hΘ hβ η hη hL 𝒪 hk hN hK κ hκ w a2 a3 a4]
    change _ = κ * (κ * @ite ℝ (BClass.join p.1 p.2 = y) (Classical.propDecidable _) ((s p.1 p.2 : ℝ) * Weyl.unionInt F G w p) 0)
    rw [if_pos a1]; ring
  have e3 : κ * ((b.partsOff : ℝ) * blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη b w univ) = ∑ p ∈ T, κ * (κ * t p) := key.trans e1
  change _ = ∑ᶠ p, t p
  rw [show (∑ᶠ p, t p) = ∑ p ∈ T, t p from
    finsum_eq_sum_of_support_subset t fun p hp => Finset.mem_coe.2 (Finset.mem_union_left _ (hfin.mem_toFinset.2 hp))]
  rw [show G.c y w = blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη b w univ / κ from h.blockCoeff_eq_measure hn hR 𝔉 hρ Θ β hΘ hβ η hη hL 𝒪 κ y3 w]
  rw [← Finset.mul_sum, ← Finset.mul_sum, show b.partsOff = j + 1 from hy] at e3
  have e4 := mul_left_cancel₀ hκ e3
  push_cast at e4
  rw [mul_div_assoc', e4, mul_div_cancel_left₀ _ hκ]

end SpherePerturbation

end SFT
