import SFT.Building.PeriodBound
import SFT.Invariance.BlockAlgebra
import SFT.Invariance.DecoWeights
import SFT.Invariance.HamiltonianHat
import SFT.Invariance.HolomorphicMonomials

/-!
# The count with one block

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4: the comparison of two choices of the perturbation. The curves in the cobordism are replaced by the solutions `β = b ⊔ c` in the space of all buildings, where `c` is a constant sphere with three marked points whose value is prescribed. The floor with `c` is the level which cannot be shifted. The components `b` on this floor form the *block*; `b` need not be connected and can be empty.

* `Building.sphereInv`: the invariant of a constant sphere with three marked points.
* **`Building.BlockCount δ par bp`**: the signed weights of the solutions `β = b ⊔ c` of index `0`, for all decorations of the ends.
* **`Building.BlockBoundaryIdentity hN C₀ B C₁`**: the boundary points of the one-dimensional solution spaces are the pairs (rigid curve of `C₀` below, block above) and (block below, rigid curve of `C₁` above), with trivial cylinders. For each invariant the two sums of signed weights are equal.
* `Building.BlockCount.series`: the generating series `U` of the blocks in the second completion.
* **`Building.BlockBoundaryIdentity.intertwines`**: `H₀ U = U H₁`.
* `Building.BlockCount.IsNormalized`, `Building.BlockCount.IsHol`: the only solution with `b = ∅` is the constant sphere, with weight `1`; for the others there is a holomorphic building with the invariant of `b`. **`Building.BlockCount.exists_series_eq`**: then `U = 1 + N`, where `N` is even with monomials in `holMons`.
* **`Building.exists_intertwines`**, `Building.exists_homologyEquiv`: the homology rings of `H₀` and `H₁` are isomorphic, by conjugation with `1 + N`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function
open scoped Manifold ContDiff NNReal
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. Lengths -/

theorem Weyl.PMatch.length_restN {O : Type*} {A N : List O} (e : Weyl.PMatch A N) : e.restN.length + e.dom.card = N.length := by
  classical
  have h1 : e.restN.length = (Finset.univ.filter fun j => j ∉ Set.range e.f).card := by
    rw [Weyl.PMatch.restN, List.length_map, Weyl.PMatch.freeN, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1; ext j; simp
  have h2 : e.dom.card = (Finset.univ.filter fun j => j ∈ Set.range e.f).card := by
    rw [← Fintype.card_coe, ← Finset.card_univ, ← Finset.card_map e.f]
    congr 1; ext j; simp
  have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N.length))) (fun j => j ∈ Set.range e.f)
  rw [Finset.card_univ, Fintype.card_fin] at h3
  rw [h1, h2, add_comm]; exact h3

theorem Weyl.PMatch.length_restP {O : Type*} {A N : List O} (e : Weyl.PMatch A N) : e.restP.length + e.dom.card = A.length := by
  classical
  have h1 : e.restP.length = (Finset.univ.filter fun j => j ∉ e.dom).card := by
    rw [Weyl.PMatch.restP, List.length_map, Weyl.PMatch.freeP, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1; ext j; simp
  have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin A.length))) (fun j => j ∈ e.dom)
  rw [Finset.card_univ, Fintype.card_fin, Finset.filter_mem_eq_inter, Finset.univ_inter] at h3
  omega

/-- The empty word is `1`. -/
theorem Weyl.word_nil_apply {O : Type*} {V : Weyl.Vars O} : (Weyl.word V [] []).1 0 = 1 := by
  have h1 : Weyl.word V [] [] = 1 := by simp [Weyl.word]
  rw [h1, Weyl.one_val (K := 0), Weyl.WHat.one_apply, if_pos rfl]

namespace Building

/-- **The invariant of a constant sphere with three marked points**: area `0`, `χ = 2`, three marked points, no punctures. -/
def sphereInv : Invariants H := ((0, 2, 3), 0, 0)

section Ends

variable {k : ℕ} {δ : OrbitsStar H → ℝ} {α : Building H k δ} {bp : orbits H → Q}

theorem EndsGood.neg_eq (h : EndsGood α) (d : Deco bp α) : α.inv.2.1 = (((goodWord α d.N).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) := by
  rw [← map_orbit_goodWord fun y hy => h y (Or.inr ((d.memN y).1 hy))]; exact labels_eq_coe d.nodupN d.memN _

theorem EndsGood.pos_eq (h : EndsGood α) (d : Deco bp α) : α.inv.2.2 = (((goodWord α d.P).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) := by
  rw [← map_orbit_goodWord fun y hy => h y (Or.inl ((d.memP y).1 hy))]; exact labels_eq_coe d.nodupP d.memP _

/-- `χ = -2 ∑ (g - 1) - #N - #P`, with the words of the ends. -/
theorem EndsGood.euler (h : EndsGood α) (d : Deco bp α) :
    α.inv.1.2.1 = -(2 * (α.cls.1.1.sum - Multiset.card α.cls.1.1) + (goodWord α d.N).length + (goodWord α d.P).length) := by
  have h1 : ∀ s : Multiset ℤ, (s.map fun g => 2 - 2 * g).sum = -(2 * (s.sum - Multiset.card s)) := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons g s ih => rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.card_cons, ih]; push_cast; ring
  have h2 : Multiset.card α.type.2.2.1 = (goodWord α d.N).length := (congrArg Multiset.card (h.neg_eq d)).trans (by simp)
  have h3 : Multiset.card α.type.2.2.2 = (goodWord α d.P).length := (congrArg Multiset.card (h.pos_eq d)).trans (by simp)
  rw [α.euler_eq, h1, h2, h3]
  change -(2 * (α.type.1.sum - (Multiset.card α.type.1 : ℤ))) - _ - _ = -(2 * (α.type.1.sum - (Multiset.card α.type.1 : ℤ)) + _ + _)
  ring

theorem EndsGood.sumT_neg [T2Space Q] [CompactSpace Q] (hN : H.IsNondegenerate) (par : orbits H → ZMod 2) (h : EndsGood α) (d : Deco bp α) :
    ((goodWord α d.N).map (vars hN par).T).sum = totalPeriod α.inv.2.1 := by
  rw [sumT_goodWord hN par fun y hy => h y (Or.inr ((d.memN y).1 hy)), ← labels_eq_coe d.nodupN d.memN]; rfl

theorem EndsGood.sumT_pos [T2Space Q] [CompactSpace Q] (hN : H.IsNondegenerate) (par : orbits H → ZMod 2) (h : EndsGood α) (d : Deco bp α) :
    ((goodWord α d.P).map (vars hN par).T).sum = totalPeriod α.inv.2.2 := by
  rw [sumT_goodWord hN par fun y hy => h y (Or.inl ((d.memP y).1 hy)), ← labels_eq_coe d.nodupP d.memP]; rfl

end Ends

variable [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J} {par : orbits H → ZMod 2} {bp : orbits H → Q}

/-! ## 2. The contribution of a pair, for monomials -/

section Pair

variable {u v : Building H 3 (δ.δ 0).δ}

/-- The monomial of the joined building. -/
def pairMon (dv : Deco bp v) (du : Deco bp u) (h : ℤ) (p : Weyl.PMatch (goodWord v dv.P) (goodWord u du.N)) : Weyl.Mon (Good H) :=
  ⟨Weyl.cnt (p.restN ++ goodWord v dv.N), Weyl.cnt (goodWord u du.P ++ p.restP), h + p.dom.card, v.cls.2 + u.cls.2⟩

/-- The monomial and the invariant of a joined building, if one of the two parts contains the marked sphere. -/
theorem monInv_pairMon {dv : Deco bp v} {du : Deco bp u} {h : ℤ} (hm : v.inv.1.2.2 + u.inv.1.2.2 = 3)
    (hχ : v.inv.1.2.1 + u.inv.1.2.1 = 2 - (2 * h + (goodWord v dv.N).length + (goodWord v dv.P).length + (goodWord u du.N).length + (goodWord u du.P).length)) (p : Weyl.PMatch (goodWord v dv.P) (goodWord u du.N)) :
    pairInv dv du p = monInv (pairMon dv du h p) + sphereInv := by
  have h1 := p.length_restN
  have h2 := p.length_restP
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
  · exact (add_zero _).symm
  · change v.inv.1.2.1 + u.inv.1.2.1 = -(2 * (h + p.dom.card) + ((Weyl.cnt (p.restN ++ goodWord v dv.N)).degree : ℤ) + ((Weyl.cnt (goodWord u du.P ++ p.restP)).degree : ℤ)) + 2
    rw [Weyl.degree_cnt, Weyl.degree_cnt, List.length_append, List.length_append, hχ]
    omega
  · change v.inv.1.2.2 + u.inv.1.2.2 = 0 + 3
    rw [hm]
  · exact ((add_zero _).trans (ends_cnt _)).symm
  · exact ((add_zero _).trans (ends_cnt _)).symm

theorem allGood_ends (a : Good H →₀ ℕ) : AllGood (SFT.ends a) := fun o ho => by
  obtain ⟨g, -, rfl⟩ := Multiset.mem_map.1 ho; exact ⟨g, rfl⟩

open Classical in
/-- **The contribution of a pair, for monomials.** -/
theorem DecoWeight.pair_sum_mon (C₁ C₂ : DecoWeight δ par bp) (hN : H.IsNondegenerate) (dv : Deco bp v) (du : Deco bp u) (hv : v.data.top = 0) (hu : u.data.top = 0) (w : ℚ) (h : ℤ) (m : Weyl.Mon (Good H))
    (hm : EndsGood v → EndsGood u → C₁.σ v dv ≠ 0 → C₂.σ u du ≠ 0 → v.inv.1.2.2 + u.inv.1.2.2 = 3 ∧
      v.inv.1.2.1 + u.inv.1.2.1 = 2 - (2 * h + (goodWord v dv.N).length + (goodWord v dv.P).length + (goodWord u du.N).length + (goodWord u du.P).length)) :
    ∑ᶠ M ∈ {M : PMatching v u | (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).inv = monInv m + sphereInv},
      (w * faceSign M dv (RigidCount.fitTo dv du M) par * C₂.σ _ (RigidCount.fitTo dv du M) * C₁.σ _ dv) • joinWord M dv (RigidCount.fitTo dv du M) (vars hN par) =
    ∑ p : Weyl.PMatch (goodWord v dv.P) (goodWord u du.N) with pairMon dv du h p = m,
      ((w * (if EndsGood v then C₁.σ v dv else 0) * (if EndsGood u then C₂.σ u du else 0)) * p.ksign (goodWord v dv.N) (goodWord u du.P) (vars hN par) * ∏ i : p.dom, ((vars hN par).κ ((goodWord v dv.P).get i.1) : ℚ)) •
        Weyl.word (vars hN par) (p.restN ++ goodWord v dv.N) (goodWord u du.P ++ p.restP) := by
  rw [C₁.pair_sum C₂ hN dv du hv hu w _ (fun o ho => allGood_ends m.q o ((add_zero (SFT.ends m.q)) ▸ ho)) (fun o ho => allGood_ends m.p o ((add_zero (SFT.ends m.p)) ▸ ho))]
  by_cases h0 : EndsGood v ∧ EndsGood u ∧ C₁.σ v dv ≠ 0 ∧ C₂.σ u du ≠ 0
  · obtain ⟨h1, h2⟩ := hm h0.1 h0.2.1 h0.2.2.1 h0.2.2.2
    refine Finset.sum_congr (Finset.filter_congr fun p _ => ?_) fun _ _ => rfl
    rw [monInv_pairMon h1 h2 p]
    exact ⟨fun h3 => monInv_injective (add_right_cancel h3), fun h3 => by rw [h3]⟩
  · have h1 : w * (if EndsGood v then C₁.σ v dv else 0) * (if EndsGood u then C₂.σ u du else 0) = 0 := by
      by_contra h2
      have h3 := right_ne_zero_of_mul (left_ne_zero_of_mul h2)
      have h4 := right_ne_zero_of_mul h2
      exact h0 ⟨(ite_ne_right_iff.1 h3).1, (ite_ne_right_iff.1 h4).1, (ite_ne_right_iff.1 h3).2, (ite_ne_right_iff.1 h4).2⟩
    rw [h1]; simp only [zero_mul, zero_smul, Finset.sum_const_zero]

end Pair

/-! ## 3. The signed weights of the blocks -/

/-- **The signed weights of the blocks.** `σ β d` is the signed weight of the solution `β` for the decoration `d` of its free ends, where the solutions are the buildings `β = b ⊔ c` of height one, `c` a constant sphere with three marked points and a prescribed value, `b` the block, of index `0` and without trivial cylinders; `σ β d = 0` for all other buildings.

*Signs*: the orientation of the solution space is that of `b`, for the order of the ends given by `d` (positive ends first), after the equation for `c` is oriented such that `c` alone counts `+1`. -/
structure BlockCount (δ : WeightSequence J) (par : orbits H → ZMod 2) (bp : orbits H → Q) extends DecoWeight δ par bp where
  /-- the marked points are the three points on `c` -/
  marks : ∀ β d, σ β d ≠ 0 → β.data.mark.ncard = 3
  /-- a block has index `0` -/
  even : ∀ β d, σ β d ≠ 0 → Weyl.wpar (ptPar par β) (d.P ++ d.N) = 0
  /-- compactness; `-χ` bounds the genera and the number of the ends -/
  finite : ∀ C : ℝ, {z : Cl H 3 (δ.δ 0).δ | (∃ d, σ z.out d ≠ 0) ∧ totalPeriod z.out.inv.2.2 ≤ C ∧ z.out.inv.1.1 ≤ C ∧ -(z.out.inv.1.2.1 : ℝ) ≤ C}.Finite

/-- **The boundary identity with one block.** Let `i` be the invariant of a joined building with good orbits at the free ends. The boundary points of the one-dimensional solution spaces with this invariant are the buildings with two floors: a rigid curve of `C₀` on the lower floor and a block on the upper floor, or a block on the lower floor and a rigid curve of `C₁` on the upper floor, and trivial cylinders. These are the joined buildings along all partial matchings `M`, **the empty one included**, since the solutions need not be connected. The identity says that the two sums of signed weights, with the words of the free ends, are equal.

*From the perturbation*: if one adds the identities of the finitely many classes with solutions which belong to `i`, one obtains this one.
*Signs*: the boundary orientation at a joined building is the orientation glued from the upper and the lower floor, in this order, times `(-1)^(ind D)` for the operator `D` of the upper floor, before the division by the shift. The operator of a block `v ⊔ c` has the index `ind v + 2 n`, `ind v = 0`, which is even, since the value of `c` in `Q` is free there; the one of a rigid curve has the index `1`. So the sign is `+1` if the block is above and `-1` if the curve is above. The orientation of `Q` passes the factor of the rigid curve without a sign, since the index of the curve is `0` after the division. So the two sorts of points have opposite signs, and the comparison with the order of the free ends is `faceSign` for both. -/
def BlockBoundaryIdentity (hN : H.IsNondegenerate) (C₀ : RigidCount δ par bp) (B : BlockCount δ par bp) (C₁ : RigidCount δ par bp) : Prop :=
  ∀ i : Invariants H, AllGood i.2.1 → AllGood i.2.2 →
    ∀ (d : ∀ (x : ClOne δ × ClOne δ) (_ : PMatching x.1.1.out x.2.1.out), Deco bp x.1.1.out) (d' : ∀ (x : ClOne δ × ClOne δ) (_ : PMatching x.1.1.out x.2.1.out), Deco bp x.2.1.out), (∀ x M, Fits M (d x M) (d' x M)) →
      ∑ᶠ x : ClOne δ × ClOne δ, ∑ᶠ M ∈ {M : PMatching x.1.1.out x.2.1.out | (joinOut x M).inv = i},
        (wt x.1.1.out * wt x.2.1.out * faceSign M (d x M) (d' x M) par * B.σ _ (d' x M) * C₀.σ _ (d x M)) • joinWord M (d x M) (d' x M) (vars hN par) =
      ∑ᶠ x : ClOne δ × ClOne δ, ∑ᶠ M ∈ {M : PMatching x.1.1.out x.2.1.out | (joinOut x M).inv = i},
        (wt x.1.1.out * wt x.2.1.out * faceSign M (d x M) (d' x M) par * C₁.σ _ (d' x M) * B.σ _ (d x M)) • joinWord M (d x M) (d' x M) (vars hN par)

/-! ## 4. The generating series -/

variable {K : ℝ≥0}

/-- The bound of the periods for the ends of the solutions. -/
def DecoWeight.PeriodBound (C : DecoWeight δ par bp) (K : ℝ≥0) : Prop := ∀ α d, C.σ α d ≠ 0 → totalPeriod α.inv.2.1 ≤ totalPeriod α.inv.2.2 + K * α.inv.1.1

namespace BlockCount

variable (B : BlockCount δ par bp) (hN : H.IsNondegenerate) (r : ℚ)

open Classical in
/-- **The blocks as a family of even words**, for one decoration of each building. The coefficient is `r σ/#Aut`, without a sign from the negative ends; `r` is a normalization, `r = #Aut c` for the marked sphere `c`. The exponent of `ħ` is `∑ (g - 1)` over the connected parts of `b`; the marked sphere is subtracted. -/
def blocks (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (hK : B.toDecoWeight.PeriodBound K) : Weyl.Blocks (vars hN par) K (ClOne δ) where
  N x := goodWord x.1.out (dec _).N
  P x := goodWord x.1.out (dec _).P
  h x := x.1.out.cls.1.1.sum - Multiset.card x.1.out.cls.1.1 + 1
  A x := x.1.out.cls.2
  c x := if EndsGood x.1.out then r * (wt x.1.out * B.σ _ (dec x.1.out)) else 0
  period := by
    refine ⟨0, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hx
    refine ⟨by rw [neg_zero]; exact x.1.out.area_nonneg, ?_⟩
    rw [h1.sumT_neg hN par, h1.sumT_pos hN par, add_zero]
    exact hK _ _ (right_ne_zero_of_mul (right_ne_zero_of_mul h2))
  finite C := by
    refine ((B.finite C).preimage (f := fun x : ClOne δ => x.1) Subtype.val_injective.injOn).subset fun x hx => ?_
    obtain ⟨hx, h2, h3, h4⟩ := hx
    obtain ⟨h1, h5⟩ := ite_ne_right_iff.1 hx
    refine ⟨⟨_, right_ne_zero_of_mul (right_ne_zero_of_mul h5)⟩, (h1.sumT_pos hN par _).symm.trans_le h2, h3, ?_⟩
    change -((x.1.out.inv.1.2.1 : ℤ) : ℝ) ≤ C
    rw [h1.euler (dec _)]
    push_cast at h4 ⊢
    linarith
  even x hx := by
    obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hx
    rw [parity_goodWord hN par fun y hy => h1 y (Or.inl (((dec _).memP y).1 hy)), parity_goodWord hN par fun y hy => h1 y (Or.inr (((dec _).memN y).1 hy)), ← Weyl.wpar_append]
    exact B.even _ _ (right_ne_zero_of_mul (right_ne_zero_of_mul h2))

/-- **The generating series of the blocks.** -/
def series (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (hK : B.toDecoWeight.PeriodBound K) : Weyl.WHat (vars hN par) K := (B.blocks hN r dec hK).sum

theorem grade_series (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (hK : B.toDecoWeight.PeriodBound K) : Weyl.WHat.grade (B.series hN r dec hK) = B.series hN r dec hK := (B.blocks hN r dec hK).grade_sum

/-- **The series does not depend on the decorations.** -/
theorem series_indep (dec dec' : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (hK : B.toDecoWeight.PeriodBound K) : B.series hN r dec' hK = B.series hN r dec hK := by
  classical
  refine Weyl.WHat.ext fun m => finsum_congr fun x => ?_
  have e : ∀ dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α, ((B.blocks hN r dec hK).term x).1 = (if EndsGood x.1.out then r * wt x.1.out else 0) •
      ((B.σ _ (dec x.1.out) • Weyl.word (vars hN par) (goodWord x.1.out (dec _).N) (goodWord x.1.out (dec _).P)) * Weyl.mon (vars hN par) ⟨0, 0, x.1.out.cls.1.1.sum - Multiset.card x.1.out.cls.1.1 + 1, x.1.out.cls.2⟩) := fun dec => by
    change (if EndsGood x.1.out then r * (wt x.1.out * B.σ _ (dec x.1.out)) else 0) • (Weyl.word _ _ _ * _) = _
    rw [smul_mul_assoc, smul_smul]
    split_ifs
    · rw [mul_assoc]; rfl
    · rw [zero_mul]; rfl
  change ((B.blocks hN r dec' hK).term x).1.1 m = ((B.blocks hN r dec hK).term x).1.1 m
  rw [e, e]
  by_cases h : EndsGood x.1.out
  · rw [B.smul_word_indep hN h (dec _) (dec' _)]
  · rw [if_neg h, zero_smul, zero_smul]

/-- An isomorphism class with a nonzero coefficient. -/
theorem exists_of_series_ne {dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α} {hK : B.toDecoWeight.PeriodBound K} {m : Weyl.Mon (Good H)} (h : (B.series hN r dec hK).1 m ≠ 0) :
    ∃ (β : Building H 3 (δ.δ 0).δ) (d : Deco bp β), B.σ β d ≠ 0 ∧ β.inv = monInv m + sphereInv := by
  classical
  obtain ⟨x, h1, h2, -⟩ := (B.blocks hN r dec hK).exists_of_sum_ne h
  obtain ⟨h3, h4⟩ := ite_ne_right_iff.1 h1
  have h5 := right_ne_zero_of_mul (right_ne_zero_of_mul h4)
  refine ⟨_, _, h5, ?_⟩
  rw [h2]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
  · exact (add_zero _).symm
  · change _ = -((B.blocks hN r dec hK).typ x).nu + 2
    rw [Weyl.Fam.nu_typ, h3.euler (dec _)]
    change _ = -(2 * (x.1.out.cls.1.1.sum - Multiset.card x.1.out.cls.1.1 + 1) + ((goodWord x.1.out (dec _).N).length : ℤ) + ((goodWord x.1.out (dec _).P).length : ℤ)) + 2
    ring
  · exact (congrArg ncard (inter_univ _)).trans (B.marks _ _ h5)
  · exact (h3.neg_eq (dec _)).trans ((add_zero _).trans (ends_cnt _)).symm
  · exact (h3.pos_eq (dec _)).trans ((add_zero _).trans (ends_cnt _)).symm

end BlockCount

/-! ## 5. The boundary identity for the words -/

theorem RigidCount.period_pieces (C : RigidCount δ par bp) (hN : H.IsNondegenerate) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (hK : C.deco.PeriodBound K) (x : ClOne δ) (hx : (C.pieces hN dec).c x ≠ 0) :
    (((C.pieces hN dec).N x).map (vars hN par).T).sum ≤ (((C.pieces hN dec).P x).map (vars hN par).T).sum + K * (C.pieces hN dec).A x + 0 := by
  classical
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hx
  have e1 := h1.sumT_neg hN par (dec x.1.out)
  have e2 := h1.sumT_pos hN par (dec x.1.out)
  have h3 := hK _ _ (right_ne_zero_of_mul h2)
  rw [← e1, ← e2] at h3
  rw [add_zero]; exact h3

variable (hN : H.IsNondegenerate) {C₀ C₁ : RigidCount δ par bp} {B : BlockCount δ par bp}

theorem ncard_mark {α : Building H 3 (δ.δ 0).δ} : α.inv.1.2.2 = α.data.mark.ncard := congrArg ncard (inter_univ _)

/-- The Euler characteristic of a rigid curve. -/
theorem RigidCount.euler (C : RigidCount δ par bp) {α : Building H 3 (δ.δ 0).δ} (d : Deco bp α) (h : C.σ α d ≠ 0) (hg : EndsGood α) :
    α.inv.1.2.2 = 0 ∧ α.inv.1.2.1 = -(2 * (α.cls.1.1.sum - 1) + (goodWord α d.N).length + (goodWord α d.P).length) := by
  obtain ⟨-, h1, h2, -⟩ := C.rigid _ _ h
  refine ⟨by rw [ncard_mark, h1, ncard_empty], ?_⟩
  rw [hg.euler d, show Multiset.card α.cls.1.1 = 1 from h2]; rfl

/-- **The boundary identity with one block for the words.** -/
theorem BlockBoundaryIdentity.words (hB : BlockBoundaryIdentity hN C₀ B C₁) (r : ℚ) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (hK : B.toDecoWeight.PeriodBound K) (h₀ : C₀.deco.PeriodBound K) (h₁ : C₁.deco.PeriodBound K) :
    Weyl.BlockBoundary (C₀.pieces hN dec) (B.blocks hN r dec hK) (C₁.pieces hN dec) (C₀.period_pieces hN dec h₀) (C₁.period_pieces hN dec h₁) := fun m => by
  classical
  have key := hB (monInv m + sphereInv) (fun o ho => allGood_ends m.q o ((add_zero (SFT.ends m.q)) ▸ ho)) (fun o ho => allGood_ends m.p o ((add_zero (SFT.ends m.p)) ▸ ho))
    (fun x _ => dec x.1.1.out) (fun x M => RigidCount.fitTo (dec _) (dec _) M) fun x M => RigidCount.fits_fitTo _ _ M
  have e1 : ∀ x : ClOne δ × ClOne δ, ((C₀.pieces hN dec).fam 0 (C₀.period_pieces hN dec h₀)).face (B.blocks hN r dec hK).toFam ((C₀.pieces hN dec).c x.1 * (B.blocks hN r dec hK).c x.2) x.1 x.2 m =
      r • ∑ᶠ M ∈ {M : PMatching x.1.1.out x.2.1.out | (joinOut x M).inv = monInv m + sphereInv}, (wt x.1.1.out * wt x.2.1.out * faceSign M (dec _) (RigidCount.fitTo (dec _) (dec _) M) par * B.σ _ (RigidCount.fitTo (dec _) (dec _) M) * C₀.σ _ (dec x.1.1.out)) •
        joinWord M (dec _) (RigidCount.fitTo (dec _) (dec _) M) (vars hN par) := fun x => by
    have h := C₀.deco.pair_sum_mon B.toDecoWeight hN (dec x.1.1.out) (dec x.2.1.out) x.1.2 x.2.2 (wt x.1.1.out * wt x.2.1.out)
      (x.1.1.out.cls.1.1.sum - 1 + (x.2.1.out.cls.1.1.sum - Multiset.card x.2.1.out.cls.1.1 + 1)) m fun g1 g2 s1 s2 => by
        obtain ⟨a1, a2⟩ := C₀.euler _ s1 g1
        refine ⟨by rw [a1, ncard_mark, B.marks _ _ s2], ?_⟩
        rw [a2, g2.euler (dec _)]; ring
    refine Eq.trans ?_ (congrArg (r • ·) h.symm)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_smul]
    have hk : ∀ s t : ℚ, (if EndsGood x.1.1.out then wt x.1.1.out * C₀.σ _ (dec x.1.1.out) else 0) * (if EndsGood x.2.1.out then r * (wt x.2.1.out * B.σ _ (dec x.2.1.out)) else 0) * s * t =
        r * (wt x.1.1.out * wt x.2.1.out * (if EndsGood x.1.1.out then C₀.σ _ (dec x.1.1.out) else 0) * (if EndsGood x.2.1.out then B.σ _ (dec x.2.1.out) else 0) * s * t) := fun s t => by
      split_ifs <;> ring
    exact congrArg (· • _) (hk _ _)
  have e2 : ∀ x : ClOne δ × ClOne δ, (B.blocks hN r dec hK).toFam.face ((C₁.pieces hN dec).fam 0 (C₁.period_pieces hN dec h₁)) ((B.blocks hN r dec hK).c x.1 * (C₁.pieces hN dec).c x.2) x.1 x.2 m =
      r • ∑ᶠ M ∈ {M : PMatching x.1.1.out x.2.1.out | (joinOut x M).inv = monInv m + sphereInv}, (wt x.1.1.out * wt x.2.1.out * faceSign M (dec _) (RigidCount.fitTo (dec _) (dec _) M) par * C₁.σ _ (RigidCount.fitTo (dec _) (dec _) M) * B.σ _ (dec x.1.1.out)) •
        joinWord M (dec _) (RigidCount.fitTo (dec _) (dec _) M) (vars hN par) := fun x => by
    have h := B.toDecoWeight.pair_sum_mon C₁.deco hN (dec x.1.1.out) (dec x.2.1.out) x.1.2 x.2.2 (wt x.1.1.out * wt x.2.1.out)
      ((x.1.1.out.cls.1.1.sum - Multiset.card x.1.1.out.cls.1.1 + 1) + (x.2.1.out.cls.1.1.sum - 1)) m fun g1 g2 s1 s2 => by
        obtain ⟨a1, a2⟩ := C₁.euler _ s2 g2
        refine ⟨by rw [a1, ncard_mark, B.marks _ _ s1], ?_⟩
        rw [a2, g1.euler (dec _)]; ring
    refine Eq.trans ?_ (congrArg (r • ·) h.symm)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_smul]
    have hk : ∀ s t : ℚ, (if EndsGood x.1.1.out then r * (wt x.1.1.out * B.σ _ (dec x.1.1.out)) else 0) * (if EndsGood x.2.1.out then wt x.2.1.out * C₁.σ _ (dec x.2.1.out) else 0) * s * t =
        r * (wt x.1.1.out * wt x.2.1.out * (if EndsGood x.1.1.out then B.σ _ (dec x.1.1.out) else 0) * (if EndsGood x.2.1.out then C₁.σ _ (dec x.2.1.out) else 0) * s * t) := fun s t => by
      split_ifs <;> ring
    exact congrArg (· • _) (hk _ _)
  rw [finsum_congr e1, finsum_congr e2, ← smul_finsum, ← smul_finsum]
  exact congrArg (r • ·) key

/-- **`H₀ U = U H₁`** in the second completion, from the boundary identity with one block. -/
theorem BlockBoundaryIdentity.intertwines (hB : BlockBoundaryIdentity hN C₀ B C₁) (r : ℚ) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (hK : B.toDecoWeight.PeriodBound K) (h₀ : C₀.deco.PeriodBound K) (h₁ : C₁.deco.PeriodBound K) :
    Weyl.toHat (vars hN par) K ⟨C₀.hamiltonian hN dec, (C₀.pieces hN dec).H_mem_hatSub 0 (C₀.period_pieces hN dec h₀)⟩ * B.series hN r dec hK =
      B.series hN r dec hK * Weyl.toHat (vars hN par) K ⟨C₁.hamiltonian hN dec, (C₁.pieces hN dec).H_mem_hatSub 0 (C₁.period_pieces hN dec h₁)⟩ := (hB.words hN r dec hK h₀ h₁).intertwines

/-! ## 6. The normalization -/

namespace BlockCount

variable (B)

/-- **The solution without block**: the constant sphere `c₀` with three marked points has weight `1`, and it is the only solution with its invariant. -/
structure IsNormalized (c₀ : Building H 3 (δ.δ 0).δ) : Prop where
  top : c₀.data.top = 0
  inv : c₀.inv = sphereInv
  one : ∀ d, B.σ c₀ d = 1
  only : ∀ β d, B.σ β d ≠ 0 → β.inv = sphereInv → Nonempty (Iso c₀ β)

/-- **Solutions only near holomorphic buildings**: for every solution `b ⊔ c` with `b ≠ ∅` there is a holomorphic building, connected or not, with the invariant of `b`. -/
def IsHol : Prop := ∀ β d, B.σ β d ≠ 0 → β.inv = sphereInv ∨ ∃ t, maxHeight δ t ≠ 0 ∧ β.inv = t + sphereInv

variable {B}

theorem monInv_zero : monInv (0 : Weyl.Mon (Good H)) = 0 := by
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (Prod.ext (map_zero SFT.ends) (map_zero SFT.ends))
  change -(2 * (0 : ℤ) + (((0 : Good H →₀ ℕ).degree : ℕ) : ℤ) + (((0 : Good H →₀ ℕ).degree : ℕ) : ℤ)) = 0
  simp

/-- The coefficient of `1` is `1`. -/
theorem series_zero {c₀ : Building H 3 (δ.δ 0).δ} (h : B.IsNormalized c₀) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (hK : B.toDecoWeight.PeriodBound K) : (B.series hN (wt c₀)⁻¹ dec hK).1 0 = 1 := by
  classical
  obtain ⟨f⟩ : Nonempty (Iso c₀ c₀.toCl.out) := (toCl_eq_iff.1 (toCl_out c₀.toCl)).map Iso.symm
  have ht : c₀.toCl.out.data.top = 0 := f.top.trans h.top
  let x₀ : ClOne δ := ⟨c₀.toCl, ht⟩
  have hi : c₀.toCl.out.inv = sphereInv := (inv_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt).trans h.inv
  have hneg : ∀ d : Deco bp c₀.toCl.out, d.N = [] ∧ d.P = [] := fun d => by
    have h1 : ((d.N.map c₀.toCl.out.data.orbit : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = 0 := (labels_eq_coe d.nodupN d.memN _).symm.trans (congrArg (fun t => t.2.1) hi)
    have h2 : ((d.P.map c₀.toCl.out.data.orbit : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = 0 := (labels_eq_coe d.nodupP d.memP _).symm.trans (congrArg (fun t => t.2.2) hi)
    exact ⟨List.map_eq_nil_iff.1 (Multiset.coe_eq_zero _ |>.1 h1), List.map_eq_nil_iff.1 (Multiset.coe_eq_zero _ |>.1 h2)⟩
  set d₀ := dec c₀.toCl.out with hd₀
  obtain ⟨n0, p0⟩ := hneg d₀
  have hg : EndsGood c₀.toCl.out := fun x hx => by
    rcases hx with hx | hx
    · have := (d₀.memP x).2 hx; rw [p0] at this; simp at this
    · have := (d₀.memN x).2 hx; rw [n0] at this; simp at this
  have hσ : B.σ _ d₀ = 1 := by
    obtain ⟨n1, p1⟩ := hneg (Deco.map f (Deco.map f.symm d₀))
    have h1 : B.σ _ (Deco.map f (Deco.map f.symm d₀)) = B.σ c₀ (Deco.map f.symm d₀) := B.iso f _ _ rfl rfl fun x _ => ⟨1, one_pos, by
      rw [one_smul]
      change f.φ.D (f.φ.φ.symm (f.φ.φ x)) ((Deco.map f.symm d₀).ray (f.φ.φ.symm (f.φ.φ x))) = _
      rw [f.φ.φ.symm_apply_apply]⟩
    have h2 : B.σ _ (Deco.map f (Deco.map f.symm d₀)) = B.σ _ d₀ := by
      have h3 := B.smul_word_indep hN hg d₀ (Deco.map f (Deco.map f.symm d₀))
      rw [n0, p0, n1, p1] at h3
      have h4 := congrArg (fun f => f.1 0) h3
      change _ * (Weyl.word (vars hN par) [] []).1 0 = _ * (Weyl.word (vars hN par) [] []).1 0 at h4
      rwa [Weyl.word_nil_apply, mul_one, mul_one] at h4
    rw [← h2, h1, h.one]
  have hc : (B.blocks hN (wt c₀)⁻¹ dec hK).c x₀ = 1 := by
    change (if EndsGood c₀.toCl.out then (wt c₀)⁻¹ * (wt c₀.toCl.out * B.σ _ d₀) else 0) = 1
    rw [if_pos hg, hσ, mul_one, ← wt_congr f, inv_mul_cancel₀ (wt_pos le_rfl (δ.δ 0).pos (δ.δ 0).lt c₀).ne']
  have hinv : ∀ x : ClOne δ, (B.blocks hN (wt c₀)⁻¹ dec hK).c x ≠ 0 → (0 : Weyl.Mon (Good H)) = (B.blocks hN (wt c₀)⁻¹ dec hK).typ x → x = x₀ := fun x hx h0 => by
    obtain ⟨g1, g2⟩ := ite_ne_right_iff.1 hx
    have g3 := right_ne_zero_of_mul (right_ne_zero_of_mul g2)
    have hν := (B.blocks hN (wt c₀)⁻¹ dec hK).nu_typ x
    rw [← h0] at hν
    have hq := congrArg Weyl.Mon.q h0
    have hp := congrArg Weyl.Mon.p h0
    have e : x.1.out.inv = sphereInv := by
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
      · exact (congrArg Weyl.Mon.A h0).symm
      · rw [g1.euler (dec _)]
        have h8 : (0 : Weyl.Mon (Good H)).nu = 0 := neg_injective (congrArg (fun t : Invariants H => t.1.2.1) monInv_zero)
        rw [h8] at hν
        change (0 : ℤ) = 2 * (x.1.out.cls.1.1.sum - Multiset.card x.1.out.cls.1.1 + 1) + (goodWord x.1.out (dec _).N).length + (goodWord x.1.out (dec _).P).length at hν
        change _ = (2 : ℤ)
        linarith
      · exact ncard_mark.trans (B.marks _ _ g3)
      · exact (g1.neg_eq (dec _)).trans ((ends_cnt _).symm.trans ((congrArg SFT.ends hq).symm.trans (map_zero _)))
      · exact (g1.pos_eq (dec _)).trans ((ends_cnt _).symm.trans ((congrArg SFT.ends hp).symm.trans (map_zero _)))
    obtain ⟨f'⟩ := h.only _ _ g3 e
    exact Subtype.ext ((toCl_out x.1).symm.trans (toCl_eq_iff.2 ⟨f'.symm⟩))
  have h1 : (B.series hN (wt c₀)⁻¹ dec hK).1 0 = ((B.blocks hN (wt c₀)⁻¹ dec hK).term x₀).1.1 0 :=
    finsum_eq_single _ x₀ fun x hx => by
      by_contra h2
      obtain ⟨g1, g2, -⟩ := (B.blocks hN (wt c₀)⁻¹ dec hK).term_ne h2
      exact hx (hinv x g1 g2)
  rw [h1]
  change (B.blocks hN (wt c₀)⁻¹ dec hK).c x₀ * (Weyl.wordT _ (goodWord c₀.toCl.out d₀.N) (goodWord c₀.toCl.out d₀.P) (c₀.toCl.out.cls.1.1.sum - Multiset.card c₀.toCl.out.cls.1.1 + 1) c₀.toCl.out.cls.2).1 0 = 1
  have hh : c₀.toCl.out.cls.1.1.sum - Multiset.card c₀.toCl.out.cls.1.1 + 1 = 0 := by
    have h2 := hg.euler d₀
    rw [hi, n0, p0] at h2
    change (2 : ℤ) = -(2 * (_ - _) + ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ)) at h2
    push_cast at h2; linarith
  have hA : c₀.toCl.out.cls.2 = 0 := congrArg (fun t => t.1.1) hi
  rw [hc, one_mul, hh, hA, n0, p0, Weyl.wordT_zero]
  exact Weyl.word_nil_apply

/-- **`U = 1 + N`**, with `N` even and all monomials of `N` in `holMons`. -/
theorem exists_series_eq {c₀ : Building H 3 (δ.δ 0).δ} (h : B.IsNormalized c₀) (hh : B.IsHol) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (hK : B.toDecoWeight.PeriodBound K) (hM : Weyl.Elementary (vars hN par) K (holMons δ)) :
    ∃ N : Weyl.WHat (vars hN par) K, B.series hN (wt c₀)⁻¹ dec hK = 1 + N ∧ Weyl.HasFactors (holMons δ) N ∧ Weyl.WHat.grade N = N := by
  refine ⟨B.series hN (wt c₀)⁻¹ dec hK - 1, by abel, fun m hm => ?_, ?_⟩
  · have e : (B.series hN (wt c₀)⁻¹ dec hK - 1).1 m = (B.series hN (wt c₀)⁻¹ dec hK).1 m - (1 : Weyl.WHat (vars hN par) K).1 m := by
      rw [sub_eq_add_neg, sub_eq_add_neg, ← Weyl.WHat.neg_apply]; rfl
    rw [e, Weyl.WHat.one_apply] at hm
    by_cases h0 : m = 0
    · rw [h0, B.series_zero hN h, if_pos rfl, sub_self] at hm; exact absurd rfl hm
    rw [if_neg h0, sub_zero] at hm
    obtain ⟨β, d, h1, h2⟩ := B.exists_of_series_ne hN _ hm
    rcases hh β d h1 with h3 | ⟨t, h3, h4⟩
    · refine absurd (monInv_injective ?_) h0
      rw [monInv_zero]
      exact add_right_cancel ((h2.symm.trans h3).trans (zero_add _).symm)
    · have h5 : m ∈ holMons δ := by
        change maxHeight δ (monInv m) ≠ 0
        rwa [add_right_cancel (h2.symm.trans h4)]
      exact ⟨{m}, Multiset.singleton_ne_zero _, hM.isJoin h5⟩
  · have e : ∀ f g : Weyl.WHat (vars hN par) K, Weyl.WHat.grade (f - g) = Weyl.WHat.grade f - Weyl.WHat.grade g := fun f g => map_sub (Weyl.parityHat (vars hN par) K).σ f g
    rw [e, B.grade_series, Weyl.WHat.grade_one]

end BlockCount

/-! ## 7. The isomorphism -/

/-- The conditions `Elementary` for a larger constant. -/
theorem _root_.SFT.Weyl.Elementary.mono {O : Type*} {V : Weyl.Vars O} {K K' : ℝ≥0} {M₀ : Set (Weyl.Mon O)} (h : Weyl.Elementary V K M₀) (hK : K ≤ K') : Weyl.Elementary V K' M₀ where
  area_nonneg := h.area_nonneg
  period b hb := (h.period b hb).trans (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (h.area_nonneg b hb)) _)
  nu_pos := h.nu_pos
  finite := h.finite

/-- **Invariance of the homology from one count.** There is a constant `K` which depends only on `Q`, `λ`, `ω`, `J`, with the following property. Let `C₀`, `C₁` be two counts of rigid curves with `H₀ H₀ = 0`, `H₁ H₁ = 0`, in classes with holomorphic buildings, and `B` a count of blocks which satisfies the boundary identity between them, is normalized and has its solutions only near holomorphic buildings. Then there is an even `N` in the second completion with monomials in `holMons` such that `1 + N` is invertible and `H₀ (1 + N) = (1 + N) H₁`. So conjugation with `1 + N` is an isomorphism of the homology rings. -/
theorem exists_intertwines (J : H.CompatibleJ) (hN : H.IsNondegenerate) (par : orbits H → ZMod 2) :
    ∃ K : ℝ≥0, ∀ (bp : orbits H → Q) (δ : WeightSequence J), ModuliCompact δ → ∀ (C₀ C₁ : RigidCount δ par bp) (B : BlockCount δ par bp) (c₀ : Building H 3 (δ.δ 0).δ) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α),
      (∀ α d, C₀.σ α d ≠ 0 → maxHeight δ α.inv ≠ 0) → (∀ α d, C₁.σ α d ≠ 0 → maxHeight δ α.inv ≠ 0) → B.IsHol → B.IsNormalized c₀ →
      ∀ (b₀ : BoundaryIdentity hN C₀) (b₁ : BoundaryIdentity hN C₁), BlockBoundaryIdentity hN C₀ B C₁ →
      ∃ (h₀ : C₀.hamiltonian hN dec ∈ Weyl.hatSub (vars hN par) K) (h₁ : C₁.hamiltonian hN dec ∈ Weyl.hatSub (vars hN par) K) (hM : Weyl.Elementary (vars hN par) K (holMons δ)) (hK : B.toDecoWeight.PeriodBound K)
        (N : Weyl.WHat (vars hN par) K) (hf : Weyl.HasFactors (holMons δ) N), B.series hN (wt c₀)⁻¹ dec hK = 1 + N ∧
        Weyl.Intertwines (C₀.hamiltonianHat hN dec h₀ b₀) (C₁.hamiltonianHat hN dec h₁ b₁) (Weyl.geomUnit hM hf) := by
  obtain ⟨K₁, hK₁, hp⟩ := exists_period_bound J
  obtain ⟨K₂, he⟩ := exists_elementary_holMons J hN par
  refine ⟨max ⟨K₁, hK₁⟩ K₂, fun bp δ hc C₀ C₁ B c₀ dec a₀ a₁ hh hc₀ b₀ b₁ hB => ?_⟩
  have hbd : ∀ t : Invariants H, maxHeight δ t ≠ 0 → totalPeriod t.2.1 ≤ totalPeriod t.2.2 + (max ⟨K₁, hK₁⟩ K₂ : ℝ≥0) * t.1.1 := fun t ht => by
    obtain ⟨γ, h1, rfl⟩ := maxHeight_ne_zero_iff.1 ht
    have h2 := (abs_le.1 (hp δ γ h1)).1
    have h3 : K₁ * γ.inv.1.1 ≤ (max ⟨K₁, hK₁⟩ K₂ : ℝ≥0) * γ.inv.1.1 := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (le_max_left (⟨K₁, hK₁⟩ : ℝ≥0) K₂)) γ.area_nonneg
    linarith
  have p₀ : C₀.deco.PeriodBound (max ⟨K₁, hK₁⟩ K₂) := fun α d h => hbd _ (a₀ α d h)
  have p₁ : C₁.deco.PeriodBound (max ⟨K₁, hK₁⟩ K₂) := fun α d h => hbd _ (a₁ α d h)
  have pB : B.toDecoWeight.PeriodBound (max ⟨K₁, hK₁⟩ K₂) := fun β d h => by
    rcases hh β d h with h1 | ⟨t, h1, h2⟩
    · rw [h1]; change totalPeriod (0 : Multiset (OrbitsStar H)) ≤ totalPeriod (0 : Multiset (OrbitsStar H)) + _ * (0 : ℝ); rw [mul_zero, add_zero]
    · rw [h2]
      change totalPeriod (t.2.1 + 0) ≤ totalPeriod (t.2.2 + 0) + _ * (t.1.1 + 0)
      rw [add_zero, add_zero, add_zero]; exact hbd t h1
  have hM := (he δ hc).mono (le_max_right (⟨K₁, hK₁⟩ : ℝ≥0) K₂)
  obtain ⟨N, h1, h2, h3⟩ := BlockCount.exists_series_eq hN hc₀ hh dec pB hM
  refine ⟨(C₀.pieces hN dec).H_mem_hatSub 0 (C₀.period_pieces hN dec p₀), (C₁.pieces hN dec).H_mem_hatSub 0 (C₁.period_pieces hN dec p₁), hM, pB, N, h2, h1, Weyl.intertwines_geomUnit hM h2 h3 ?_⟩
  have h4 := hB.intertwines hN (wt c₀)⁻¹ dec pB p₀ p₁
  rw [h1] at h4
  exact h4

/-- **The homology rings of two counts are isomorphic**, if there is a count of blocks between them. -/
theorem exists_homologyEquiv (J : H.CompatibleJ) (hN : H.IsNondegenerate) (par : orbits H → ZMod 2) :
    ∃ K : ℝ≥0, ∀ (bp : orbits H → Q) (δ : WeightSequence J), ModuliCompact δ → ∀ (C₀ C₁ : RigidCount δ par bp) (B : BlockCount δ par bp) (c₀ : Building H 3 (δ.δ 0).δ) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α),
      (∀ α d, C₀.σ α d ≠ 0 → maxHeight δ α.inv ≠ 0) → (∀ α d, C₁.σ α d ≠ 0 → maxHeight δ α.inv ≠ 0) → B.IsHol → B.IsNormalized c₀ →
      ∀ (b₀ : BoundaryIdentity hN C₀) (b₁ : BoundaryIdentity hN C₁), BlockBoundaryIdentity hN C₀ B C₁ →
      ∃ (h₀ : C₀.hamiltonian hN dec ∈ Weyl.hatSub (vars hN par) K) (h₁ : C₁.hamiltonian hN dec ∈ Weyl.hatSub (vars hN par) K),
        Nonempty ((C₀.hamiltonianHat hN dec h₀ b₀).homology ≃+* (C₁.hamiltonianHat hN dec h₁ b₁).homology) := by
  obtain ⟨K, hK⟩ := exists_intertwines J hN par
  refine ⟨K, fun bp δ hc C₀ C₁ B c₀ dec a₀ a₁ hh hc₀ b₀ b₁ hB => ?_⟩
  obtain ⟨h₀, h₁, _, _, _, _, _, h⟩ := hK bp δ hc C₀ C₁ B c₀ dec a₀ a₁ hh hc₀ b₀ b₁ hB
  exact ⟨h₀, h₁, ⟨h.homologyEquiv⟩⟩

end Building

end SFT
