import SFT.Hamiltonian.BoundarySigns
import SFT.SectionIndex.IndexSummary
import SFT.Perturbation.InductionWithData

/-!
# `H H = 0` for a consistent perturbation with orientations

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.7, 1.8 and 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 18.

* `indOdd_czParity`: the parity condition for `CZ(γ) + n - 3`, from the index formula;
* **`ConsistentPerturbation.hamiltonian_mul_self`**: let `Λ` be a consistent perturbation of `∂̄_J̃`, and `S` a system of signs of its linearized branches (`OrientationSigns`). Then the Hamiltonian of the signed counts of the rigid curves satisfies `H H = 0`. The additivity of the index and its parity are theorems, so the hypotheses are
  `2 ≤ n` for `dim Q = 2 n - 1`, the nondegeneracy, the compactness of the spaces of stable holomorphic buildings (proved: `moduliCompact` in `SFT/Compactness/CompactnessTheorem.lean`), `ConsistentPerturbation` and `OrientationSigns`.
* `PerturbationData.hamiltonian_mul_self`: the same for the perturbation of the induction over the classes.

*The conditions on the signs can be satisfied.*

* **`OrientationSigns.ofNoFaces`**: if there are no boundary points of solution spaces of dimension one, and at every rigid curve the ends are good and at most one of them is odd, then all signs may be `1`. `OrientationSigns.ofNoRigid`: the case without rigid curves.
* **`OrientationSigns.count_ofNoFaces_pos`**: for these signs the count of every rigid curve is positive, so the weights of the Hamiltonian are not zero if there is a rigid curve.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle
open ConsistentPerturbation (branchSum)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {par : orbits H → ZMod 2} {bp : orbits H → Q}

/-! ## 1. The theorem -/

theorem indOdd_czParity (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) : IndOdd R (czParity J) bp := fun _ d hi => hasInd_one_parity hn hR (isTameFredholm_rep hn hR).1 hi d

/-- **The Hamiltonian of a consistent perturbation** `Λ` with the signs `S`: the generating series of the signed counts of the rigid curves. The decorations `dec` play no role (`Building.RigidCount.hamiltonian_indep`). -/
def OrientationSigns.hamiltonian (S : OrientationSigns R 𝒰 Λ (czParity J) bp) (h : ConsistentPerturbation R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hc : ModuliCompact δ) (hN : H.IsNondegenerate)
    (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) : Weyl.W (vars hN (czParity J)) := (S.rigidCount h hn hR (isTameFredholm_rep hn hR).1 hc hN (indOdd_czParity hn hR)).hamiltonian hN dec

/-- **`H H = 0`** for a consistent perturbation of `∂̄_J̃` with a system of signs of its linearized branches. -/
theorem ConsistentPerturbation.hamiltonian_mul_self (h : ConsistentPerturbation R 𝒰 Λ) (S : OrientationSigns R 𝒰 Λ (czParity J) bp) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hc : ModuliCompact δ) (hN : H.IsNondegenerate)
    (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) : S.hamiltonian h hn hR hc hN dec * S.hamiltonian h hn hR hc hN dec = 0 :=
  S.hamiltonian_mul_self h hn hR _ hN dec hc _ (indexAdditive hn hR (isTameFredholm_rep hn hR).1)

/-- **`H H = 0`** for the perturbation which is the result of the induction over the classes. -/
theorem PerturbationData.hamiltonian_mul_self {𝒟 : BClass H → ClassData δ} (h : PerturbationData R 𝒟) (S : OrientationSigns R (unionU 𝒟) (unionΛ 𝒟) (czParity J) bp) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hc : ModuliCompact δ)
    (hN : H.IsNondegenerate) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) : S.hamiltonian (h.consistent hn hR) hn hR hc hN dec * S.hamiltonian (h.consistent hn hR) hn hR hc hN dec = 0 :=
  (h.consistent hn hR).hamiltonian_mul_self S hn hR hc hN dec

/-! ## 2. The conditions on the signs can be satisfied -/

/-- The Koszul sign of a word with at most one odd letter is `1`. -/
theorem koszul_eq_one {L : Type*} {odd : L → Prop} {src dst : List L} (hs : src.Nodup) (h : ∀ x ∈ src, ∀ y ∈ src, odd x → odd y → x = y) : Weyl.koszul odd src dst = 1 := by
  classical
  unfold Weyl.koszul
  rw [List.filter_eq_nil_iff.2 fun p _ hp => ?_, List.length_nil, pow_zero]
  obtain ⟨h1, h2, h3, -⟩ := of_decide_eq_true hp
  exact h1.ne (hs.injective_get (h _ (List.get_mem src p.1) _ (List.get_mem src p.2) h2 h3))

namespace OrientationSigns

variable (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F)

include h hR hF in
/-- **All signs `1`**: if no solution space of dimension one has a boundary point, and every rigid curve has good ends, at most one of them odd. -/
def ofNoFaces (hadd : IndexAdditive R) (h0 : ∀ α, ¬ IsFace R 𝒰 Λ α) (h1 : ∀ α, IsRigid R 𝒰 Λ α → EndsGood α ∧ ∀ x y, x ∈ α.data.pos ∨ x ∈ α.data.neg → y ∈ α.data.pos ∨ y ∈ α.data.neg → Building.ptPar par α x = 1 → Building.ptPar par α y = 1 → x = y) :
    OrientationSigns R 𝒰 Λ par bp where
  sgn _ _ _ _ := 1
  unit _ _ _ _ _ _ := Or.inl rfl
  natural {x x'} T T' f _ _ _ _ := by
    have h2 : R.g (R.S.A.X.PObj.levelVal 1 x) = R.g (R.S.A.X.PObj.levelVal 1 x') := (buildingClass_bld T T.mem).symm.trans ((buildingClass_eq.2 ⟨f⟩).trans (buildingClass_bld T' T'.mem))
    obtain ⟨φ, h3, h4⟩ := (GroupoidStr.π_eq_π_iff _).1 ((g_eq_iff R).1 h2)
    exact ⟨φ, h3.symm, h4.symm, fun _ _ => rfl⟩
  renumber x T d d' hc _ L _ := by
    have h2 := (h1 _ (hc.resolve_right (h0 _))).2
    have h3 : ∀ z ∈ d.P ++ d.N, z ∈ (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.pos ∨ z ∈ (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.neg := fun z hz => (List.mem_append.1 hz).imp (d.memP z).1 (d.memN z).1
    rw [koszul_eq_one (List.nodup_append.2 ⟨d.nodupP, d.nodupN, fun y hy z hz hyz => Set.disjoint_left.1 (T.bld (R.S.A.X.PObj.levelVal 1 x)).isBuilding.isShape.neg_pos ((d.memN z).1 hz) (hyz ▸ (d.memP y).1 hy)⟩)
      fun y hy z hz => h2 y z (h3 y hy) (h3 z hz), one_mul]
  rotate x T d d' z o hc _ _ hz ho _ _ L _ := by
    obtain ⟨g, hg⟩ := (h1 _ (hc.resolve_right (h0 _))).1 z hz
    obtain rfl := Option.some.inj (ho.symm.trans hg)
    rw [if_neg g.2, one_mul]
  product := by
    intro v u hv hu M d d' rv ru hM
    exact (h0 _ ((isFace_join_iff h hR hF hadd hv hu rv.2.1 ru.2.1 M hM).2 ⟨rv, ru⟩)).elim
  stokes := by
    intro a _ _ LN LP x T e _
    have : IsEmpty {z : Cl H 3 (δ.δ 0).δ // z.out.cls = a ∧ IsFace R 𝒰 Λ z.out} := ⟨fun z => h0 _ z.2.2⟩
    exact finsum_of_isEmpty _

include h hR hF in
/-- **The count of a rigid curve is positive** if all signs are `1`. -/
theorem count_ofNoFaces_pos (hadd : IndexAdditive R) (h0 : ∀ α, ¬ IsFace R 𝒰 Λ α) (h1 : ∀ α, IsRigid R 𝒰 Λ α → EndsGood α ∧ ∀ x y, x ∈ α.data.pos ∨ x ∈ α.data.neg → y ∈ α.data.pos ∨ y ∈ α.data.neg → Building.ptPar par α x = 1 → Building.ptPar par α y = 1 → x = y)
    {α : Building H 3 (δ.δ 0).δ} (hα : IsRigid R 𝒰 Λ α) (d : Deco bp α) : 0 < (ofNoFaces (bp := bp) h hR hF hadd h0 h1).count α d := by
  obtain ⟨x, T, ⟨f⟩⟩ := h.exists_triv hR hF hα.1.1
  rw [count_eq _ h hF (Or.inl hα) (Deco.Along.map f d)]
  have hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α := (buildingClass_bld T T.mem).symm.trans (buildingClass_eq.2 ⟨f.symm⟩)
  obtain ⟨y, hy, -, hpos, ⟨D⟩, -⟩ := h.exists_level hR hF hα.1.1 hx
  obtain rfl := R.S.A.X.PObj.levelVal_injective 1 hy
  refine Finset.sum_pos (fun L hL => ?_) (support_nonempty hF D hpos)
  change (0 : ℚ) < _ * 1
  rw [mul_one]
  exact_mod_cast pos_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hL)

include h hR hF in
/-- **No rigid curves**: then there are no boundary points, and the conditions on the signs are satisfied. -/
def ofNoRigid (hadd : IndexAdditive R) (h1 : ∀ α, ¬ IsRigid R 𝒰 Λ α) : OrientationSigns R 𝒰 Λ par bp :=
  ofNoFaces h hR hF hadd (fun α hα => by
    obtain ⟨x, hx, -⟩ := exists_isJoin_of_isFace h hR hF hα
    exact h1 _ hx) fun α hα => (h1 α hα).elim

end OrientationSigns

end SFT
