import SFT.Invariance.BlockSigns

/-!
# The homology does not depend on the perturbation

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14, 15 and 18.

Let `(λ, ω)`, `J` and the weights `δ` be fixed, and `Λ₀`, `Λ₁` two consistent perturbations of `∂̄_J̃` with signs `S₀`, `S₁`. Let `Λ` be a perturbation for the buildings with one marked sphere which is given by `Λ₀` below and by `Λ₁` above the block, with signs `S`, and `q₀` a generic value of the marked sphere.

* `sum_linearization`, `branchSum_one`: the sum of the weights of the linearized branches at `x` is `Λ(∂̄_J̃(x))`;
* `OrientationSigns.boundaryIdentity`: the boundary identity for all decorations which fit;
* `BlockSigns.IsPositiveAtSphere`: the constant sphere without block has the sign `1`; `BlockSigns.isNormalized`;
* **`exists_homologyEquiv_of_marked`**: the homology rings of the two Hamiltonians, in the second completion of the Weyl algebra, are isomorphic.

*What is assumed*: the perturbation `Λ`, the signs with their properties (`BlockSigns`), and compactness. Generic values exist (`MarkedPerturbation.dense_generic`), but the signs are given for the chosen value.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff NNRat NNReal
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle
open ConsistentPerturbation (branchSum)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} {bp : orbits H → Q} {q₀ : Q}

universe u

/-- **The sum of the weights in `T(f, Λ)(x)`** is `Λ(f(x))`. -/
theorem sum_linearization {A : SEP.{u}} {f : A.Obj → A.W} (hf : A.E.IsScFredholmSectionFunctor f) {Λ : A.W → ℚ≥0} {x : A.X.PObj.Level 1} (d : LocalLinData A Λ x) : ((linearization f Λ x).sum fun _ q => (q : ℚ)) = Λ (f (A.X.PObj.levelVal 1 x)) := by
  classical
  let ψ : GrF x →+ ℚ := Finsupp.liftAddHom fun _ => (NNRat.castHom ℚ).toAddMonoidHom
  change ψ (linearization f Λ x) = _
  have hx := A.X.PObj.toBase_levelLift d.c.isChart d.mem (levelVal_mem x)
  have hsec : A.P (f (A.X.PObj.levelVal 1 x)) = A.X.PObj.levelVal 1 x := hf.1.1.1 _
  have h2 := d.rep.2.2.2 (f (A.X.PObj.levelVal 1 x)) (by rw [hsec]; exact d.sub d.mem)
  rw [linearization_eq hf d, LocalLinData.sum, linSumIntr, linSumModelMap, map_sum, h2, hsec, NNRat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 := principal_eq_iff hf.1.1.1 (d.rep.2.1 i).1 d.sub d.mem
  rw [hx]
  by_cases h4 : d.s i (A.X.PObj.levelVal 1 x) = f (A.X.PObj.levelVal 1 x)
  · rw [if_pos (h3.2 h4), if_pos h4.symm]
    exact Finsupp.liftAddHom_apply_single _ _ _
  · rw [if_neg (mt h3.1 h4), if_neg (Ne.symm h4), map_zero, NNRat.cast_zero]

/-- The sum of the weights of the linearized branches at `x` is the value of `Λ` at `∂̄_J̃(x)`. -/
theorem branchSum_one (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {x : R.S.A.X.PObj.Level 1} (d : LocalLinData R.S.A (pullΛ R Λ) x) {s : Op R x → ℚ} (hs : ∀ L, s L = 1) :
    branchSum R Λ s = pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x)) := by
  refine Eq.trans ?_ (sum_linearization hF d)
  unfold ConsistentPerturbation.branchSum
  exact Finsupp.sum_congr fun L _ => by rw [hs, mul_one]

/-- **The boundary identity for all decorations which fit.** -/
theorem OrientationSigns.boundaryIdentity {par : orbits H → ZMod 2} (S : OrientationSigns R 𝒰 Λ par bp) (h : ConsistentPerturbation R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F)
    (hN : H.IsNondegenerate) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (hc : ModuliCompact δ) (hp : IndOdd R par bp) (hadd : IndexAdditive R) : BoundaryIdentity hN (S.rigidCount h hn hR hF hc hN hp) := by
  intro a ha g1 g2 d d' hd
  refine Eq.trans (finsum_congr fun x => finsum_mem_congr rfl fun M hM => ?_) (S.boundaryIdentityAt h hn hR hF hN dec hc hp hadd a ha g1 g2)
  by_cases hr : IsRigid R 𝒰 Λ x.1.1.out ∧ IsRigid R 𝒰 Λ x.2.1.out
  · have hg : EndsGood (joinOut x M) := (endsGood_iff (dec _)).2 (by rw [hM.2]; exact ⟨g1, g2⟩)
    have key : ∀ (e : Deco bp x.1.1.out) (e' : Deco bp x.2.1.out), Fits M e e' → (wt x.1.1.out * wt x.2.1.out * (-1) * faceSign M e e' par * S.count _ e' * S.count _ e) • joinWord M e e' (vars hN par) = (wt x.1.1.out * wt x.2.1.out) • S.faceTerm hN dec (joinOut x M) := fun e e' he => by
      rw [show S.faceTerm hN dec (joinOut x M) = _ from S.faceTerm_join h hR hF hN dec hadd x.1.2 x.2.2 hr.1 hr.2 M hM.1 hg e e' he, smul_smul]
      congr 1; ring
    rw [S.rigidCount_apply h hn hR hF hc hN hp hr.1, S.rigidCount_apply h hn hR hF hc hN hp hr.2, S.rigidCount_apply h hn hR hF hc hN hp hr.1, S.rigidCount_apply h hn hR hF hc hN hp hr.2]
    exact (key _ _ (hd x M)).trans (key _ _ (RigidCount.fits_fitTo _ _ M)).symm
  · rcases not_and_or.1 hr with h2 | h2
    · rw [S.rigidCount_zero h hn hR hF hc hN hp h2, S.rigidCount_zero h hn hR hF hc hN hp h2, mul_zero, mul_zero, zero_smul, zero_smul]
    · rw [S.rigidCount_zero h hn hR hF hc hN hp h2, S.rigidCount_zero h hn hR hF hc hN hp h2, mul_zero, mul_zero, zero_mul, zero_mul, zero_smul, zero_smul]

namespace BlockSigns

variable {S₀ : OrientationSigns R 𝒰₀ Λ₀ (czParity J) bp} {S₁ : OrientationSigns R 𝒰₁ Λ₁ (czParity J) bp} (S : BlockSigns S₀ S₁ 𝒰 Λ q₀)
  (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ)

/-- **The constant sphere has the sign `1`**, for the orientation of the marked sphere for which the derivative of its value preserves the orientation. -/
def IsPositiveAtSphere : Prop := ∀ (x : R.S.A.X.PObj.Level 1) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))), (T.bld (R.S.A.X.PObj.levelVal 1 x)).inv = sphereInv → ∀ L, S.sgn x T d L = 1

include h in
/-- **The count of the blocks is normalized**: the constant sphere with the value `q₀` has the weight `1`, and it is the only rigid block without ends. -/
theorem isNormalized (hpos : S.IsPositiveAtSphere) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (hg : IsGenericValue R 𝒰 Λ q₀) {P : Set S2} (hP : P.ncard = 3) :
    (S.blockCount h hn hR hc hN hg).IsNormalized (constSphere q₀ hP (δ.δ 0).δ) := by
  have hF := (isTameFredholm_rep hn hR).1
  refine h.isNormalized_blockCount hc hN hn hR hg _ hP fun d => ?_
  have hr := h.isRigidBlock_constSphere hn hR q₀ hP
  obtain ⟨x, T, ⟨f⟩⟩ := h.exists_triv hR hF hr.1
  have hi : (T.bld (R.S.A.X.PObj.levelVal 1 x)).inv = sphereInv := (inv_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt).trans (inv_constSphere q₀ hP)
  have hs : IsSolutionFor 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x)) := hr.1.iso ⟨f⟩
  obtain ⟨D⟩ := h.nonempty_localLinData (x := x) (buildingClass_bld T T.mem ▸ hs.1)
  refine (S.blockCount_apply h hn hR hc hN hg hr d).trans ((S.count_eq (h.isCountable hR hF) hF (Or.inl hr) (Deco.Along.map f d)).trans ?_)
  have hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (constSphere q₀ hP (δ.δ 0).δ) := (buildingClass_bld T T.mem).symm.trans (buildingClass_eq.2 ⟨f.symm⟩)
  rw [branchSum_one hF D (hpos x T _ hi), pullΛ_section hR hF.1.1.1 Λ hx, Building.cr_eq_zero_iff.2 (isHolomorphic_constSphere q₀ hP δ), h.start _ (inv_constSphere q₀ hP) hr.1.1]
  rfl

end BlockSigns

/-- **The homology does not depend on the perturbation.** There is a constant `K` which depends only on `Q`, `λ`, `ω`, `J`, with the following property. Let `Λ₀`, `Λ₁` be consistent perturbations of `∂̄_J̃` with signs `S₀`, `S₁`, let `Λ` be a perturbation for the buildings with a marked sphere which is given by `Λ₀` below and by `Λ₁` above the block, with signs `S` at a generic value `q₀`, for which the constant sphere is positive. Then the homology rings of the Hamiltonians of `Λ₀` and of `Λ₁` in the second completion are isomorphic. -/
theorem exists_homologyEquiv_of_marked (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (bp : orbits H → Q) :
    ∃ K : ℝ≥0, ∀ (δ : WeightSequence J) (hc : ModuliCompact δ) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α)
      (𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)) (Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0) (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) (_ : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (q₀ : Q) (_ : NoLowIndex R 𝒰 Λ q₀) (_ : IsGenericValue R 𝒰 Λ q₀)
      (S₀ : OrientationSigns R 𝒰₀ Λ₀ (czParity J) bp) (S₁ : OrientationSigns R 𝒰₁ Λ₁ (czParity J) bp) (S : BlockSigns S₀ S₁ 𝒰 Λ q₀), S.IsPositiveAtSphere →
      ∃ (b₀ : BoundaryIdentity hN (S₀.rigidCount h₀ hn hR (isTameFredholm_rep hn hR).1 hc hN (indOdd_czParity hn hR))) (b₁ : BoundaryIdentity hN (S₁.rigidCount h₁ hn hR (isTameFredholm_rep hn hR).1 hc hN (indOdd_czParity hn hR)))
        (k₀ : S₀.hamiltonian h₀ hn hR hc hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K) (k₁ : S₁.hamiltonian h₁ hn hR hc hN dec ∈ Weyl.hatSub (vars hN (czParity J)) K),
        Nonempty (((S₀.rigidCount h₀ hn hR (isTameFredholm_rep hn hR).1 hc hN (indOdd_czParity hn hR)).hamiltonianHat hN dec k₀ b₀).homology ≃+* ((S₁.rigidCount h₁ hn hR (isTameFredholm_rep hn hR).1 hc hN (indOdd_czParity hn hR)).hamiltonianHat hN dec k₁ b₁).homology) := by
  obtain ⟨K, hK⟩ := exists_homologyEquiv J hN (czParity J) bp
  refine ⟨K, fun δ hc R hR dec 𝒰₀ 𝒰₁ 𝒰 Λ₀ Λ₁ Λ h₀ h₁ h q₀ hq hg S₀ S₁ S hpos => ?_⟩
  have hF := (isTameFredholm_rep hn hR).1
  have hadd := indexAdditive hn hR hF
  have b₀ := S₀.boundaryIdentity h₀ hn hR hF hN dec hc (indOdd_czParity hn hR) hadd
  have b₁ := S₁.boundaryIdentity h₁ hn hR hF hN dec hc (indOdd_czParity hn hR) hadd
  have a : ∀ {𝒰' : Set (BldSpace δ)} {Λ' : FormSpace δ → ℚ≥0} (h' : ConsistentPerturbation R 𝒰' Λ') {α : Building H 3 (δ.δ 0).δ}, IsRigid R 𝒰' Λ' α → maxHeight δ α.inv ≠ 0 := fun h' α hα => h'.maxHeight_ne_zero _ hα.1.1.1 hα.1.1.2
  have : Infinite S2 := Infinite.of_injective zetaS.symm fun z w h => by
    have h1 := congrArg zetaS h
    rwa [zetaS.right_inv (by rw [zetaS_target]; trivial), zetaS.right_inv (by rw [zetaS_target]; trivial)] at h1
  obtain ⟨P, -, -, hP⟩ := (infinite_univ : (univ : Set S2).Infinite).exists_subset_ncard_eq 3
  obtain ⟨k₀, k₁, e⟩ := hK δ hc _ _ (S.blockCount h hn hR hc hN hg) (constSphere q₀ hP (δ.δ 0).δ) dec (fun α d hd => a h₀ (by_contra fun h1 => hd (if_neg h1))) (fun α d hd => a h₁ (by_contra fun h1 => hd (if_neg h1)))
    (h.isHol_blockCount hc hN hn hR hg _) (S.isNormalized h hpos hn hR hc hN hg hP) b₀ b₁ (S.blockBoundaryIdentity h h₀ h₁ hn hR hc hN hq hg dec)
  exact ⟨b₀, b₁, k₀, k₁, e⟩

end SFT
