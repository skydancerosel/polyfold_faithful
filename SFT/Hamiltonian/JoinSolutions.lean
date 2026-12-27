import SFT.Hamiltonian.BranchSolutions
import SFT.Hamiltonian.BoundaryAt

/-!
# The joined buildings which are solutions of index two

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.7, 1.8 and 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 18.

`Λ` is a consistent perturbation of `∂̄_J̃` over `𝒰`.

* `IsSolutionFor.iso`: isomorphic buildings are solutions together;
* **`ConsistentPerturbation.isSolutionFor_isJoin_iff`**: a building joined from `v` (below) and `u` (above) is a solution if and only if `v` and `u` are solutions;
* `IndexAdditive`: the index of a building whose trivial cylinders are holomorphic is the sum of the indices of its pieces which are not trivial cylinders;
* **`ConsistentPerturbation.ind_two_isJoin_iff`**: under `IndexAdditive`, the joined building is a solution with `ind D = 2` if and only if `v` and `u` are solutions with `ind D = 1`. The implication from left to right (`rigid_of_isJoin`) does not use `IndexAdditive`;
* **`ConsistentPerturbation.exists_branch_mul`**: the branches at a joined solution are the pairs of the branches at the two curves, and the weights multiply;
* **`ConsistentPerturbation.branchSum_mul`**: the same for the signed counts of the branches, up to a factor.

*A hypothesis.* `IndexAdditive` is not proved here. One inequality is `ConsistentPerturbation.sum_ind_le`; the equality is a consequence of the index formula of EGH, 1.7, for buildings.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- Isomorphic buildings are solutions together. -/
theorem IsSolutionFor.iso {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {α β : Building H 3 (δ.δ 0).δ} (h : IsSolutionFor 𝒰 Λ α) (e : Nonempty (Building.Iso α β)) : IsSolutionFor 𝒰 Λ β := by
  obtain ⟨f⟩ := e
  exact ⟨(buildingClass_eq.2 ⟨f⟩) ▸ h.1, (formClass_cr_iso f).symm ▸ h.2⟩

/-- **The index is additive**: for every building whose trivial cylinders are holomorphic, `ind D` is the sum of the `ind D_p` over the pieces of the floors which are not trivial cylinders. -/
def IndexAdditive (R : CRRep δ) : Prop :=
  ∀ (α : Building H 3 (δ.δ 0).δ) (i : ℤ) (ip : α.floorPieces → ℤ), α.CylHolomorphic → HasInd R α i → (∀ p, HasInd R (α.piece p) (ip p)) → i = ∑ p, ip p

namespace ConsistentPerturbation

variable {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F)
  {v u α : Building H 3 (δ.δ 0).δ}

include h in
/-- **A joined building is a solution if and only if the two curves are solutions.** -/
theorem isSolutionFor_isJoin_iff (hj : IsJoin le_rfl (δ.δ 0).pos v u α) : IsSolutionFor 𝒰 Λ α ↔ IsSolutionFor 𝒰 Λ v ∧ IsSolutionFor 𝒰 Λ u := by
  obtain ⟨-, hs, p, q, -, -, hall, ⟨f⟩, ⟨g⟩⟩ := hj
  constructor
  · intro hα
    exact ⟨(h.isSol_piece hα p).iso ⟨f⟩, (h.isSol_piece hα q).iso ⟨g⟩⟩
  · rintro ⟨h1, h2⟩
    refine (h.solution_iff α).2 ⟨stdCyl_iff.1 hs, fun r => ?_⟩
    rcases hall r with rfl | rfl
    · exact h1.iso ⟨f.symm⟩
    · exact h2.iso ⟨g.symm⟩

include h hR hF in
/-- **If a joined building is a solution with `ind D = 2`, the two curves are solutions with `ind D = 1`.** -/
theorem rigid_of_isJoin (hj : IsJoin le_rfl (δ.δ 0).pos v u α) (hα : IsSolutionFor 𝒰 Λ α) (hi : HasInd R α 2) : (IsSolutionFor 𝒰 Λ v ∧ HasInd R v 1) ∧ IsSolutionFor 𝒰 Λ u ∧ HasInd R u 1 := by
  obtain ⟨v', u', hj', hv, hu, hv1, hu1⟩ := (h.of_ind_two hR hF hα hi).2 hj.1
  obtain ⟨e1, e2⟩ := hj'.nonempty_iso hj
  exact ⟨⟨hv.iso e1, hv1.congr e1⟩, hu.iso e2, hu1.congr e2⟩

include h hR hF in
/-- **The joined buildings of index two.** If the index is additive, a building joined from `v` and `u` is a solution with `ind D = 2` if and only if `v` and `u` are solutions with `ind D = 1`. -/
theorem ind_two_isJoin_iff (hadd : IndexAdditive R) (hj : IsJoin le_rfl (δ.δ 0).pos v u α) : (IsSolutionFor 𝒰 Λ α ∧ HasInd R α 2) ↔ (IsSolutionFor 𝒰 Λ v ∧ HasInd R v 1) ∧ IsSolutionFor 𝒰 Λ u ∧ HasInd R u 1 := by
  classical
  refine ⟨fun hα => h.rigid_of_isJoin hR hF hj hα.1 hα.2, fun ⟨⟨h1, h2⟩, h3, h4⟩ => ?_⟩
  have hα := (h.isSolutionFor_isJoin_iff hj).2 ⟨h1, h3⟩
  refine ⟨hα, ?_⟩
  obtain ⟨-, -, p, q, hp, hq, hall, ⟨f⟩, ⟨g⟩⟩ := hj
  have hpq : p ≠ q := fun e => by rw [e, hq] at hp; exact one_ne_zero hp
  have hU : ({p, q} : Finset α.floorPieces) = Finset.univ := Finset.eq_univ_of_forall fun r => by simpa using hall r
  obtain ⟨i, hi, -⟩ := h.existsUnique_ind hR hF hα
  have h5 : ∀ r, HasInd R (α.piece r) 1 := fun r => by
    rcases hall r with rfl | rfl
    · exact h2.congr ⟨f.symm⟩
    · exact h4.congr ⟨g.symm⟩
  have h6 := hadd α i (fun _ => 1) ((h.solution_iff α).1 hα).1 hi h5
  rw [← hU, Finset.sum_pair hpq] at h6
  rw [h6] at hi
  exact hi

include h hR hF in
/-- **The branches at a joined solution are the pairs of the branches at the two curves, and the weights multiply.** There are objects `x_v`, `x_u` over the curves `v`, `u` (the points `x_b` for `b = b_v`, `b_u` of a germ of variations of `α` together with its pieces), such that for functions of the operators with `S(L) = S_v(L_v) S_u(L_u)`,
whenever the operator `L` of a branch at `α` restricts to the operators `L_v`, `L_u`, the sum over the branches at `α` is the product of the sums over the branches at `v` and at `u`. -/
theorem exists_branch_mul {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) (hj : IsJoin le_rfl (δ.δ 0).pos v u α) (hα : IsSolutionFor 𝒰 Λ α) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) :
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) (𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι)
      (bv bu : 𝒥), IsFaceGerm T xb Tb 𝔤 ∧ PieceVariations T xb Tb 𝒜 𝔤 ∧ bv ≠ bu ∧ (∀ b, b = bv ∨ b = bu) ∧ R.g (R.S.A.X.PObj.levelVal 1 (xb bv)) = buildingClass δ v ∧ R.g (R.S.A.X.PObj.levelVal 1 (xb bu)) = buildingClass δ u ∧
        ∀ {K : Type} [CommSemiring K] (c : ℚ≥0 →+* K) (S : (R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}) → K) (Sb : ∀ b, (R.S.A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 (xb b)}) → K),
          (∀ L ∈ (linearization R.F (pullΛ R Λ) x).support, ∀ Lb, (∀ b, Lb b ∈ (linearization R.F (pullΛ R Λ) (xb b)).support) → 𝔤.Related L Lb → S L = Sb bv (Lb bv) * Sb bu (Lb bu)) →
            ((linearization R.F (pullΛ R Λ) x).sum fun L q => c q * S L) = ((linearization R.F (pullΛ R Λ) (xb bv)).sum fun L q => c q * Sb bv L) * (linearization R.F (pullΛ R Λ) (xb bu)).sum fun L q => c q * Sb bu L := by
  classical
  obtain ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, e, h1, h2, he, h3⟩ := h.exists_branch_product hR hF 𝒜 hα hx
  obtain ⟨-, -, p, q, hp, hq, hall, f, g⟩ := hj
  have hpq : p ≠ q := fun e => by rw [e, hq] at hp; exact one_ne_zero hp
  have hne : e.symm p ≠ e.symm q := fun h4 => hpq (e.symm.injective h4)
  have hall' : ∀ b, b = e.symm p ∨ b = e.symm q := fun b => (hall (e b)).imp (fun h4 => (e.symm_apply_eq.2 h4.symm).symm) fun h4 => (e.symm_apply_eq.2 h4.symm).symm
  have hU : ({e.symm p, e.symm q} : Finset 𝒥) = Finset.univ := Finset.eq_univ_of_forall fun b => by simpa using hall' b
  refine ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, e.symm p, e.symm q, h1, h2, hne, hall', ?_, ?_, fun c S Sb hS => ?_⟩
  · rw [he, e.apply_symm_apply]; exact buildingClass_eq.2 f
  · rw [he, e.apply_symm_apply]; exact buildingClass_eq.2 g
  · rw [h3 c S Sb fun L hL Lb hLb hr => by rw [← hU, Finset.prod_pair hne]; exact hS L hL Lb hLb hr, ← hU, Finset.prod_pair hne]

/-! ## The signed count of the branches -/

/-- **The signed count of the branches of `Λ` at `x`**: the sum of `s(L)` over the linearizations `L` of the branches through `∂̄_J̃(x)`, with their weights. In the application `s(L)` is the sign of `L`. -/
def branchSum (R : CRRep δ) (Λ : FormSpace δ → ℚ≥0) {x : R.S.A.X.PObj.Level 1} (s : (R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}) → ℚ) : ℚ :=
  (linearization R.F (pullΛ R Λ) x).sum fun L q => (q : ℚ) * s L

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒜 : Ambient J Φ} {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {𝒥 : Type} [Fintype 𝒥] {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))}
  {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι}

include h hR hF in
/-- **The signed count at a joined solution is the product of the signed counts at the two curves**, up to the factor `t`, if this holds for the signs of the operators which are related. Here `𝔤` is any germ of variations of the solution `α` together with its two pieces, which lie over `x_{b_v}` and `x_{b_u}`. In the application `t` is the sign with which
the orientation of the boundary differs from the product orientation. -/
theorem branchSum_mul (𝔓 : PieceVariations T xb Tb 𝒜 𝔤) (hface : IsFaceGerm T xb Tb 𝔤) (hα : IsSolutionFor 𝒰 Λ α) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) {bv bu : 𝒥} (hne : bv ≠ bu) (hall : ∀ b, b = bv ∨ b = bu) (t : ℚ)
    (S : (R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}) → ℚ) (Sb : ∀ b, (R.S.A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 (xb b)}) → ℚ)
    (hS : ∀ L ∈ (linearization R.F (pullΛ R Λ) x).support, ∀ Lb, (∀ b, Lb b ∈ (linearization R.F (pullΛ R Λ) (xb b)).support) → 𝔤.Related L Lb → S L = t * Sb bu (Lb bu) * Sb bv (Lb bv)) :
    branchSum R Λ S = t * branchSum R Λ (Sb bu) * branchSum R Λ (Sb bv) := by
  classical
  have hU : ({bv, bu} : Finset 𝒥) = Finset.univ := Finset.eq_univ_of_forall fun b => by simpa using hall b
  have h1 := h.sum_branches_eq_prod hR hF 𝔓 hface hα hx (NNRat.castHom ℚ) (S := S) (Sb := fun b L => (if b = bu then t else 1) * Sb b L) fun L hL Lb hLb hr => by
    rw [← hU, Finset.prod_pair hne, if_neg hne, if_pos rfl, hS L hL Lb hLb hr]
    ring
  rw [← hU, Finset.prod_pair hne, if_neg hne, if_pos rfl] at h1
  have h2 : ((linearization R.F (pullΛ R Λ) (xb bu)).sum fun L q => NNRat.castHom ℚ q * (t * Sb bu L)) = t * branchSum R Λ (Sb bu) := by
    unfold branchSum Finsupp.sum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun L _ => mul_left_comm _ _ _
  rw [h2] at h1
  simp only [one_mul] at h1
  exact h1.trans (mul_comm _ _)

end ConsistentPerturbation

end SFT
