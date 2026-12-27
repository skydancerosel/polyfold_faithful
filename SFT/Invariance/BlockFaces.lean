import SFT.Hamiltonian.BoundaryAt
import SFT.Invariance.BlockCount
import SFT.Invariance.BlockJoin

/-!
# The boundary identity with one block, in terms of the boundary points

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.2 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14–16.

* `Building.IsBlockPair P₀ Pb P₁ x`: a pair `(v, β)` with `P₀ v`, `Pb β`, or a pair `(β, u)` with `Pb β`, `P₁ u`. In the application `P₀`, `P₁` are the rigid curves of the two perturbations, and `Pb` the rigid blocks;
* `Building.blockClasses`: the isomorphism classes of the joined buildings `join v β M`, `join β u M` with a given invariant, for all partial matchings `M`, also for `M = ∅`;
* `Building.eq_of_iso_joinOut`: such a building determines the pair of its floors;
* **`Building.blockBoundaryIdentity_of_sum`**: if the signed count `F` of the branches at the joined buildings is the product of the signed weights of the two floors with the sign `faceSign`, and with the factor `-1` if the curve is above, and if the sum of `F` over `blockClasses`, each class with the weight `1/#Aut`, is zero, then
  `BlockBoundaryIdentity` holds.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-- The indices of the sets which contain a point with `g z ≠ 0` are finitely many, if the sets are disjoint and there are finitely many such points. -/
theorem finite_index_of_disjoint {X Z V : Type*} [AddCommMonoid V] (S : X → Set Z) (hd : ∀ x y z, z ∈ S x → z ∈ S y → x = y) (g : Z → V) (hfin : {z | (∃ x, z ∈ S x) ∧ g z ≠ 0}.Finite) : {x | ∃ z ∈ S x, g z ≠ 0}.Finite :=
  (hfin.biUnion fun z _ => (show ({x | z ∈ S x} : Set X).Subsingleton from fun x hx y hy => hd x y z hx hy).finite).subset fun x ⟨z, hz, h⟩ => mem_iUnion₂.2 ⟨z, ⟨⟨x, hz⟩, h⟩, hz⟩

namespace Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J} {par : orbits H → ZMod 2} {bp : orbits H → Q}

/-- A pair of a curve below and a block above, or of a block below and a curve above. -/
def IsBlockPair (P₀ Pb P₁ : Building H 3 (δ.δ 0).δ → Prop) (x : ClOne δ × ClOne δ) : Prop := (P₀ x.1.1.out ∧ Pb x.2.1.out) ∨ (Pb x.1.1.out ∧ P₁ x.2.1.out)

/-- **The boundary points with the invariant `i`**: the isomorphism classes of the joined buildings of a curve and a block, for all partial matchings. -/
def blockClasses (P₀ Pb P₁ : Building H 3 (δ.δ 0).δ → Prop) (i : Invariants H) : Set (Cl H 3 (δ.δ 0).δ) :=
  {z | z.out.inv = i ∧ ∃ x : ClOne δ × ClOne δ, IsBlockPair P₀ Pb P₁ x ∧ ∃ M : PMatching x.1.1.out x.2.1.out, (joinOut x M).toCl = z}

/-- **The floors of a joined building determine the pair.** -/
theorem eq_of_iso_joinOut {x y : ClOne δ × ClOne δ} (nx : (∀ a, ¬ x.1.1.out.data.IsTrivialCyl a) ∧ ∀ a, ¬ x.2.1.out.data.IsTrivialCyl a) (ny : (∀ a, ¬ y.1.1.out.data.IsTrivialCyl a) ∧ ∀ a, ¬ y.2.1.out.data.IsTrivialCyl a) {M : PMatching x.1.1.out x.2.1.out} {M' : PMatching y.1.1.out y.2.1.out}
    (f : Iso (joinOut x M) (joinOut y M')) : x = y := by
  have h1 : Nonempty (Iso x.1.1.out y.1.1.out) := by
    obtain ⟨a⟩ := floorBlock_join_low y.1.2 y.2.2 M' ny.1
    obtain ⟨b⟩ := floorBlock_join_low x.1.2 x.2.2 M nx.1
    obtain ⟨c⟩ := nonempty_iso_floorBlock_of_iso f (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨b.symm.trans (c.trans a)⟩
  have h2 : Nonempty (Iso x.2.1.out y.2.1.out) := by
    obtain ⟨a⟩ := floorBlock_join_upp y.1.2 y.2.2 M' ny.2
    obtain ⟨b⟩ := floorBlock_join_upp x.1.2 x.2.2 M nx.2
    obtain ⟨c⟩ := nonempty_iso_floorBlock_of_iso f (i := 1) le_rfl le_rfl
    exact ⟨b.symm.trans (c.trans a)⟩
  have h5 := toCl_eq_iff.2 h1
  have h6 := toCl_eq_iff.2 h2
  rw [toCl_out, toCl_out] at h5 h6
  exact Prod.ext (Subtype.ext h5) (Subtype.ext h6)

variable {C₀ C₁ : RigidCount δ par bp} {B : BlockCount δ par bp} {hN : H.IsNondegenerate}

/-- **The boundary identity with one block, from the boundary points.** Let `P₀`, `Pb`, `P₁` be properties of buildings which hold where the weights of `C₀`, `B`, `C₁` are not zero, such that the buildings with these properties have no trivial cylinders, and no building has the property `Pb` and one of the other two. Let `F` be a function of the buildings which depends only on the isomorphism class. Suppose:
* (product rule) for a curve `v` below and a block `β` above, `F` is `faceSign · σ(β) σ(v)` times the word of the free ends, and for a block `β` below and a curve `u` above it is `- faceSign · σ(u) σ(β)` times this word, for all partial matchings and all decorations which fit;
* (Stokes) for every invariant `i` with good free ends, `F` is not zero at finitely many boundary points with this invariant only, and the sum of `F`, with the weights `1/#Aut`, over these boundary points is zero.

Then `BlockBoundaryIdentity` holds.

The two signs: the boundary orientation at a joined building is `(-1)^{ind D_u}` times the product orientation, where `D_u` is the operator of the upper floor before the division by the shift; `ind D_u` is `2 n` for a block and `1` for a rigid curve. -/
theorem blockBoundaryIdentity_of_sum {P₀ Pb P₁ : Building H 3 (δ.δ 0).δ → Prop} (h₀ : ∀ v d, C₀.σ v d ≠ 0 → P₀ v) (hb : ∀ β d, B.σ β d ≠ 0 → Pb β) (h₁ : ∀ u d, C₁.σ u d ≠ 0 → P₁ u)
    (n₀ : ∀ v : Building H 3 (δ.δ 0).δ, v.data.top = 0 → P₀ v → ∀ a, ¬ v.data.IsTrivialCyl a) (nb : ∀ v : Building H 3 (δ.δ 0).δ, v.data.top = 0 → Pb v → ∀ a, ¬ v.data.IsTrivialCyl a) (n₁ : ∀ v : Building H 3 (δ.δ 0).δ, v.data.top = 0 → P₁ v → ∀ a, ¬ v.data.IsTrivialCyl a)
    (d₀ : ∀ v, P₀ v → ¬ Pb v) (d₁ : ∀ v, P₁ v → ¬ Pb v)
    (F : Building H 3 (δ.δ 0).δ → Weyl.W (vars hN par)) (hF : ∀ α β, Nonempty (Iso α β) → F α = F β)
    (hupp : ∀ x : ClOne δ × ClOne δ, P₀ x.1.1.out → Pb x.2.1.out → ∀ (M : PMatching x.1.1.out x.2.1.out) (d : Deco bp x.1.1.out) (d' : Deco bp x.2.1.out), Fits M d d' → AllGood (joinOut x M).inv.2.1 → AllGood (joinOut x M).inv.2.2 →
      F (joinOut x M) = (faceSign M d d' par * B.σ _ d' * C₀.σ _ d) • joinWord M d d' (vars hN par))
    (hlow : ∀ x : ClOne δ × ClOne δ, Pb x.1.1.out → P₁ x.2.1.out → ∀ (M : PMatching x.1.1.out x.2.1.out) (d : Deco bp x.1.1.out) (d' : Deco bp x.2.1.out), Fits M d d' → AllGood (joinOut x M).inv.2.1 → AllGood (joinOut x M).inv.2.2 →
      F (joinOut x M) = (-1 * faceSign M d d' par * C₁.σ _ d' * B.σ _ d) • joinWord M d d' (vars hN par))
    (hfin : ∀ i : Invariants H, AllGood i.2.1 → AllGood i.2.2 → {z | z ∈ blockClasses P₀ Pb P₁ i ∧ F z.out ≠ 0}.Finite)
    (hsum : ∀ i : Invariants H, AllGood i.2.1 → AllGood i.2.2 → ∑ᶠ z ∈ blockClasses P₀ Pb P₁ i, wt z.out • F z.out = 0) : BlockBoundaryIdentity hN C₀ B C₁ := by
  classical
  intro i g1 g2 d d' hdd
  have hinv : ∀ {α β : Building H 3 (δ.δ 0).δ}, Iso α β → β.inv = α.inv := fun f => inv_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt
  let F' : Building H 3 (δ.δ 0).δ → Weyl.W (vars hN par) := fun α => if α.inv = i then F α else 0
  have hF' : ∀ α β, Nonempty (Iso α β) → F' α = F' β := fun α β ⟨f⟩ => by simp only [F', hinv f, hF α β ⟨f⟩]
  let S : ClOne δ × ClOne δ → Set (Cl H 3 (δ.δ 0).δ) := fun x => {z | z.out.inv = i ∧ IsBlockPair P₀ Pb P₁ x ∧ ∃ M : PMatching x.1.1.out x.2.1.out, (joinOut x M).toCl = z}
  have hS : blockClasses P₀ Pb P₁ i = {z | ∃ x, z ∈ S x} := Set.ext fun z => ⟨fun ⟨h3, x, h4, h5⟩ => ⟨x, h3, h4, h5⟩, fun ⟨x, h3, h4, h5⟩ => ⟨h3, x, h4, h5⟩⟩
  have hnt : ∀ x : ClOne δ × ClOne δ, IsBlockPair P₀ Pb P₁ x → (∀ a, ¬ x.1.1.out.data.IsTrivialCyl a) ∧ ∀ a, ¬ x.2.1.out.data.IsTrivialCyl a := fun x hx => by
    rcases hx with ⟨h3, h4⟩ | ⟨h3, h4⟩
    exacts [⟨n₀ _ x.1.2 h3, nb _ x.2.2 h4⟩, ⟨nb _ x.1.2 h3, n₁ _ x.2.2 h4⟩]
  have hd : ∀ x y z, z ∈ S x → z ∈ S y → x = y := by
    rintro x y z ⟨-, hx, M, rfl⟩ ⟨-, hy, M', hM'⟩
    obtain ⟨f⟩ := toCl_eq_iff.1 hM'
    exact eq_of_iso_joinOut (hnt x hx) (hnt y hy) f.symm
  let U : ClOne δ × ClOne δ → Weyl.W (vars hN par) := fun x => ∑ᶠ M ∈ {M : PMatching x.1.1.out x.2.1.out | (joinOut x M).inv = i}, (wt x.1.1.out * wt x.2.1.out * faceSign M (d x M) (d' x M) par * B.σ _ (d' x M) * C₀.σ _ (d x M)) • joinWord M (d x M) (d' x M) (vars hN par)
  let L : ClOne δ × ClOne δ → Weyl.W (vars hN par) := fun x => ∑ᶠ M ∈ {M : PMatching x.1.1.out x.2.1.out | (joinOut x M).inv = i}, (wt x.1.1.out * wt x.2.1.out * faceSign M (d x M) (d' x M) par * C₁.σ _ (d' x M) * B.σ _ (d x M)) • joinWord M (d x M) (d' x M) (vars hN par)
  change ∑ᶠ x, U x = ∑ᶠ x, L x
  have hU : ∀ x, ¬ (P₀ x.1.1.out ∧ Pb x.2.1.out) → U x = 0 := fun x hx => finsum_mem_eq_zero_of_forall_eq_zero fun M _ => by
    rcases not_and_or.1 hx with h3 | h3
    · rw [by_contra fun h4 => h3 (h₀ _ (d x M) h4), mul_zero, zero_smul]
    · rw [by_contra fun h4 => h3 (hb _ (d' x M) h4), mul_zero, zero_mul, zero_smul]
  have hL : ∀ x, ¬ (Pb x.1.1.out ∧ P₁ x.2.1.out) → L x = 0 := fun x hx => finsum_mem_eq_zero_of_forall_eq_zero fun M _ => by
    rcases not_and_or.1 hx with h3 | h3
    · rw [by_contra fun h4 => h3 (hb _ (d x M) h4), mul_zero, zero_smul]
    · rw [by_contra fun h4 => h3 (h₁ _ (d' x M) h4), mul_zero, zero_mul, zero_smul]
  -- the terms of one pair
  have hsj : ∀ x, IsBlockPair P₀ Pb P₁ x → ∑ᶠ z ∈ S x, wt z.out • F z.out = (wt x.1.1.out * wt x.2.1.out) • ∑ᶠ M : PMatching x.1.1.out x.2.1.out, F' (joinOut x M) := fun x hx => by
    rw [← sum_join (hk := le_rfl) (hδ := (δ.δ 0).pos) (hδ' := (δ.δ 0).lt) x.1.2 x.2.2 (hnt x hx).1 (hnt x hx).2 F' hF']
    refine finsum_congr fun z => ?_
    rw [finsum_eq_if, finsum_eq_if]
    by_cases hz : z ∈ range fun M : PMatching x.1.1.out x.2.1.out => (join le_rfl (δ.δ 0).pos (δ.δ 0).lt x.1.2 x.2.2 M).toCl
    · rw [if_pos hz]
      by_cases hi : z.out.inv = i
      · rw [if_pos (show z ∈ S x from ⟨hi, hx, hz⟩)]
        simp only [F', if_pos hi]
      · rw [if_neg fun h3 : z ∈ S x => hi h3.1]
        simp only [F', if_neg hi, smul_zero]
    · rw [if_neg hz, if_neg fun h3 : z ∈ S x => hz h3.2.2]
  have hterm : ∀ x (c : ℚ) (G : PMatching x.1.1.out x.2.1.out → Weyl.W (vars hN par)), (∀ M, (joinOut x M).inv = i → c • G M = (wt x.1.1.out * wt x.2.1.out) • F (joinOut x M)) → c • ∑ᶠ M ∈ {M : PMatching x.1.1.out x.2.1.out | (joinOut x M).inv = i}, G M = (wt x.1.1.out * wt x.2.1.out) • ∑ᶠ M : PMatching x.1.1.out x.2.1.out, F' (joinOut x M) := fun x c G h3 => by
    have := PMatching.finite le_rfl (δ.δ 0).pos (δ.δ 0).lt x.1.1.out x.2.1.out
    let _ := Fintype.ofFinite (PMatching x.1.1.out x.2.1.out)
    rw [smul_finsum_mem (Set.toFinite _), finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.smul_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [finsum_eq_if]
    split_ifs with h4
    · simp only [F']
      rw [if_pos (show (joinOut x M).inv = i from h4)]
      exact h3 M h4
    · simp only [F']
      rw [if_neg (show ¬ (joinOut x M).inv = i from h4), smul_zero]
  have key : ∀ x, U x - L x = ∑ᶠ z ∈ S x, wt z.out • F z.out := fun x => by
    by_cases hx : IsBlockPair P₀ Pb P₁ x
    swap
    · have h9 : ∑ᶠ z ∈ S x, wt z.out • F z.out = 0 := finsum_mem_eq_zero_of_forall_eq_zero fun z hz => (hx hz.2.1).elim
      rw [h9, hU x fun h3 => hx (Or.inl h3), hL x fun h3 => hx (Or.inr h3), sub_zero]
    rw [hsj x hx]
    rcases hx with hx | hx
    · rw [hL x fun h3 => d₀ _ hx.1 h3.1, sub_zero, ← one_smul ℚ (U x)]
      refine hterm x 1 _ fun M hM => ?_
      rw [hupp x hx.1 hx.2 M _ _ (hdd x M) (hM ▸ g1) (hM ▸ g2), smul_smul, smul_smul]
      congr 1; ring
    · rw [hU x fun h3 => d₁ _ hx.2 h3.2, zero_sub, ← neg_one_smul ℚ (L x)]
      refine hterm x (-1) _ fun M hM => ?_
      rw [hlow x hx.1 hx.2 M _ _ (hdd x M) (hM ▸ g1) (hM ▸ g2), smul_smul, smul_smul]
      congr 1; ring
  have hfin' : {z | (∃ x, z ∈ S x) ∧ wt z.out • F z.out ≠ 0}.Finite := (hfin i g1 g2).subset fun z ⟨h3, h4⟩ => ⟨by rw [hS]; exact h3, fun h5 => h4 (by rw [h5, smul_zero])⟩
  have hI := finite_index_of_disjoint S hd (fun z => wt z.out • F z.out) hfin'
  have hne : ∀ x, U x - L x ≠ 0 → x ∈ {x | ∃ z ∈ S x, wt z.out • F z.out ≠ 0} := fun x hx => by
    by_contra h3
    refine hx ((key x).trans (finsum_mem_eq_zero_of_forall_eq_zero fun z hz => ?_))
    by_contra h4
    exact h3 ⟨z, hz, h4⟩
  have fU : (support U).Finite := hI.subset fun x hx => hne x (by
    have h3 : P₀ x.1.1.out ∧ Pb x.2.1.out := by_contra fun h3 => hx (hU x h3)
    rw [hL x fun h4 => d₀ _ h3.1 h4.1, sub_zero]; exact hx)
  have fL : (support L).Finite := hI.subset fun x hx => hne x (by
    have h3 : Pb x.1.1.out ∧ P₁ x.2.1.out := by_contra fun h3 => hx (hL x h3)
    rw [hU x fun h4 => d₁ _ h3.2 h4.2, zero_sub]; exact neg_ne_zero.2 hx)
  rw [← sub_eq_zero, ← finsum_sub_distrib fU fL, finsum_congr key, finsum_finsum_mem_of_disjoint S hd (fun z => wt z.out • F z.out) hfin', ← hS]
  exact hsum i g1 g2

end Building

end SFT
