import GWMemoir.General.IndependenceCovers
import GWMemoir.General.Theorem112Final

/-!
# The invariants do not depend on the covering family

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), §1.4,
Theorem 1.12 and Appendix 5.11.

Let `(A_i)` and `(A'_j)` be two coverings of the space of stable maps by lifted families, adapted to the maps on surfaces without
nodes (`CoversSmoothPart`).  They define two strong bundles over `Z_{g,m,A}` with sections `∂̄_J` and their complex orientations.
Both are compared with those of the union `A ⊔ A'`, which is again such a covering.

## Main results

* `coversSmoothPart_sum`: the union of the coverings;
* **`integral_typeEv_eq_of_covers`**, **`count_typeEv_eq_of_covers`**: for a closed form `τ` on `Q^m` the integrals (for index `0` the
  counts) of `ev^*τ` over the solution sets of admissible perturbations are the same for `A` and for `A'`, for all control pairs;
* **`isTypeInvariant_unique_of_covers`**, **`isTypeInvariantZero_unique_of_covers`**: the multilinear form `Φ` of Theorem 1.12 is
  the same for `A` and for `A'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
  Polyfold.SBLocalization
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GoodData GoodData.UniformizingDomain LiftedChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}

/-! ## 1. The union of two coverings -/

section Union

variable {κ κ' : Type} {A : κ → LiftedChart om m δ J} {A' : κ' → LiftedChart om m δ J}

/-- The union of a covering with a family is a covering. -/
theorem covers_sum
    (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space), Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
    (γ : StableMap om m 3 (δ 0)) : ∃ (i : κ ⊕ κ') (x : (Sum.elim A A' i).V.Space),
      Nonempty (StableMap.Iso γ (fam (Sum.elim A A' i).hT (par x))) :=
  let ⟨i, x, h⟩ := hcov γ; ⟨Sum.inl i, x, h⟩

/-- The union of a covering adapted to the maps on surfaces without nodes with a family is adapted to them. -/
theorem coversSmoothPart_sum {hJ : IsTame om J} (hA : CoversSmoothPart hJ A) : CoversSmoothPart hJ (Sum.elim A A') :=
  fun B x hx hx' => let ⟨i, y, h⟩ := hA B x hx hx'; ⟨Sum.inl i, y, h⟩

theorem estimates_sum (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hest' : ∀ i, (A' i).V.CRSectionEstimates (A' i).short) :
    ∀ i : κ ⊕ κ', (Sum.elim A A' i).V.CRSectionEstimates (Sum.elim A A' i).short
  | Sum.inl i => hest i
  | Sum.inr i => hest' i

end Union

/-! ## 2. Independence of the covering -/

section Final

variable [Nontrivial E] (h213 : Theorem_2_13 Unit .exponential) (hJ : IsCompatible om J) (h0 : 0 < δ 0)
  (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) (g : ℤ)
  (c : Module.Dual ℝ (DeRhamH2 E Q)) (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ))
  {κ κ' : Type} (A : κ → LiftedChart om m δ J) (A' : κ' → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hcov' : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ') (x : (A' i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A' i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hest' : ∀ i, (A' i).V.CRSectionEstimates (A' i).short)
  (hA : CoversSmoothPart hJ.isTame A) (hA' : CoversSmoothPart hJ.isTame A')

/-- The evaluation maps of the bundle given by the covering `A`. -/
abbrev gwEvaluation : ScMap (typePolyfoldBundle h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).polyfold
    (powClass E Q m) := typeEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)

private theorem gwProduct_eq_pullback (n : ℕ) {d : Fin m → ℕ} (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) :
    typeProduct h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) n α =
      (gwEvaluation h0 h1 g c D A hcov).pullback n (closedPowProduct Homeomorph.ulift Homeomorph.ulift n α).1 :=
  evProduct_eq_pullback Homeomorph.ulift Homeomorph.ulift (gwEvaluation h0 h1 g c D A hcov) n α

include h213 hmono hlt in
private theorem canonicalInput_gw {n : ℕ} (hd : IsExpectedIndex m J g c n) :
    CanonicalInput_all (gwOrientation hJ h0 h1 g c D A hcov hest hA) n :=
  ⟨(g2cCR_theorem_1_11 (isZhou_type D.metrizable_natTop) (isEffective_type D.metrizable_natTop) _ _ _ _ _
    (type_crProps h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest)).1,
    isIndexAt_gwSection h213 h0 h1 hmono hlt g c D A hcov hest hd rfl⟩

set_option maxHeartbeats 2000000 in -- the section and its orientation are unfolded
include h213 hmono hlt in
/-- The integrals for a covering `A` and for a covering `B` which contains `A` as the subfamily `B ∘ f` agree. -/
private theorem integral_eq_of_comp {ι : Type} (B : ι → LiftedChart om m δ J) (f : κ → ι) (hf : (fun i => B (f i)) = A)
    (hcovB : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : ι) (x : (B i).V.Space), Nonempty (StableMap.Iso γ (fam (B i).hT (par x))))
    (hestB : ∀ i, (B i).V.CRSectionEstimates (B i).short) (hAB : CoversSmoothPart hJ.isTame B) {k : ℕ}
    (hd : IsExpectedIndex m J g c (k + 1 : ℕ)) {P : OrientedPerturbation (gwSection h0 h1 g c D A hcov hest).1 k}
    {R : OrientedPerturbation (gwSection h0 h1 g c D B hcovB hestB).1 k}
    (hP : P ∈ admissiblePerturbations (gwOrientation hJ h0 h1 g c D A hcov hest hA) k)
    (hR : R ∈ admissiblePerturbations (gwOrientation hJ h0 h1 g c D B hcovB hestB hAB) k)
    {τ : ScForm (powClass E Q m) (k + 1)} (hτ : ScForm.d τ = 0) :
    P.integral ((gwEvaluation h0 h1 g c D A hcov).pullback (k + 1) τ) = R.integral ((gwEvaluation h0 h1 g c D B hcovB).pullback (k + 1) τ) := by
  subst hf
  have key := integral_typeEv_eq_of_subfamily h0 h1 g c D.metrizable_natTop B f hcovB hcov (D.liftedTransitionsSmooth B) hJ.isTame
    (fun _ _ h => let ⟨V, _, hV⟩ := D.T_germ h; ⟨V, hV⟩) hAB hA hestB
    (compact_solutionSet_gwSection h213 hJ h0 h1 hmono hlt g c D B hcovB hestB) (k := k)
    (canonicalInput_gw h213 hJ h0 h1 hmono hlt g c D B hcovB hestB hAB hd) (P' := P) (P := R) hP hR (τ := τ) hτ
  refine Eq.trans ?_ (key.trans ?_)
  · with_reducible rfl
  · with_reducible rfl

set_option maxHeartbeats 2000000 in -- the section and its orientation are unfolded
include h213 hmono hlt in
/-- The counts for a covering `A` and for a covering `B` which contains `A` as the subfamily `B ∘ f` agree. -/
private theorem count_eq_of_comp {ι : Type} (B : ι → LiftedChart om m δ J) (f : κ → ι) (hf : (fun i => B (f i)) = A)
    (hcovB : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : ι) (x : (B i).V.Space), Nonempty (StableMap.Iso γ (fam (B i).hT (par x))))
    (hestB : ∀ i, (B i).V.CRSectionEstimates (B i).short) (hAB : CoversSmoothPart hJ.isTame B)
    (hd : IsExpectedIndex m J g c (0 : ℕ)) {P : PointOrientedPerturbation (gwSection h0 h1 g c D A hcov hest).1}
    {R : PointOrientedPerturbation (gwSection h0 h1 g c D B hcovB hestB).1}
    (hP : P ∈ admissiblePointPerturbations (gwOrientation hJ h0 h1 g c D A hcov hest hA))
    (hR : R ∈ admissiblePointPerturbations (gwOrientation hJ h0 h1 g c D B hcovB hestB hAB))
    {τ : ScForm (powClass E Q m) 0} (hτ : ScForm.d τ = 0) :
    P.count ((gwEvaluation h0 h1 g c D A hcov).pullback 0 τ) = R.count ((gwEvaluation h0 h1 g c D B hcovB).pullback 0 τ) := by
  subst hf
  have key := count_typeEv_eq_of_subfamily h0 h1 g c D.metrizable_natTop B f hcovB hcov (D.liftedTransitionsSmooth B) hJ.isTame
    (fun _ _ h => let ⟨V, _, hV⟩ := D.T_germ h; ⟨V, hV⟩) hAB hA hestB
    (compact_solutionSet_gwSection h213 hJ h0 h1 hmono hlt g c D B hcovB hestB)
    (canonicalInput_gw h213 hJ h0 h1 hmono hlt g c D B hcovB hestB hAB hd) (P' := P) (P := R) hP hR (τ := τ) hτ
  refine Eq.trans ?_ (key.trans ?_)
  · with_reducible rfl
  · with_reducible rfl

include h213 hmono hlt in
/-- **The integrals of Theorem 1.12 do not depend on the covering family** (positive index): for a closed form `τ` on `Q^m`,

`∫_{(S(∂̄_J, λ), ϑ)} ev^*τ = ∫_{(S(∂̄_J, λ'), ϑ')} ev^*τ`

for the sections `∂̄_J` of the bundles given by `A` and by `A'`, their complex orientations and all admissible perturbations. -/
theorem integral_typeEv_eq_of_covers {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ))
    {P : OrientedPerturbation (gwSection h0 h1 g c D A hcov hest).1 k} {P' : OrientedPerturbation (gwSection h0 h1 g c D A' hcov' hest').1 k}
    (hP : P ∈ admissiblePerturbations (gwOrientation hJ h0 h1 g c D A hcov hest hA) k)
    (hP' : P' ∈ admissiblePerturbations (gwOrientation hJ h0 h1 g c D A' hcov' hest' hA') k)
    {τ : ScForm (powClass E Q m) (k + 1)} (hτ : ScForm.d τ = 0) :
    P.integral ((gwEvaluation h0 h1 g c D A hcov).pullback (k + 1) τ) =
      P'.integral ((gwEvaluation h0 h1 g c D A' hcov').pullback (k + 1) τ) := by
  obtain ⟨R, hR⟩ := admissiblePerturbations_nonempty
    (type_bump h0 h1 g c D.metrizable_natTop (Sum.elim A A') (covers_sum hcov) (D.liftedTransitionsSmooth _))
    (type_boundary h0 h1 g c D.metrizable_natTop (Sum.elim A A') (covers_sum hcov) (D.liftedTransitionsSmooth _))
    (compact_solutionSet_gwSection h213 hJ h0 h1 hmono hlt g c D (Sum.elim A A') (covers_sum hcov) (estimates_sum hest hest'))
    (canonicalInput_gw h213 hJ h0 h1 hmono hlt g c D (Sum.elim A A') (covers_sum hcov) (estimates_sum hest hest') (coversSmoothPart_sum hA) hd)
  exact (integral_eq_of_comp h213 hJ h0 h1 hmono hlt g c D A hcov hest hA (Sum.elim A A') Sum.inl rfl (covers_sum hcov)
    (estimates_sum hest hest') (coversSmoothPart_sum hA) hd hP hR hτ).trans
    (integral_eq_of_comp h213 hJ h0 h1 hmono hlt g c D A' hcov' hest' hA' (Sum.elim A A') Sum.inr rfl (covers_sum hcov)
      (estimates_sum hest hest') (coversSmoothPart_sum hA) hd hP' hR hτ).symm

include h213 hmono hlt in
/-- **The counts of Theorem 1.12 do not depend on the covering family** (index `0`). -/
theorem count_typeEv_eq_of_covers (hd : IsExpectedIndex m J g c (0 : ℕ))
    {P : PointOrientedPerturbation (gwSection h0 h1 g c D A hcov hest).1} {P' : PointOrientedPerturbation (gwSection h0 h1 g c D A' hcov' hest').1}
    (hP : P ∈ admissiblePointPerturbations (gwOrientation hJ h0 h1 g c D A hcov hest hA))
    (hP' : P' ∈ admissiblePointPerturbations (gwOrientation hJ h0 h1 g c D A' hcov' hest' hA'))
    {τ : ScForm (powClass E Q m) 0} (hτ : ScForm.d τ = 0) :
    P.count ((gwEvaluation h0 h1 g c D A hcov).pullback 0 τ) = P'.count ((gwEvaluation h0 h1 g c D A' hcov').pullback 0 τ) := by
  obtain ⟨R, hR⟩ := admissiblePointPerturbations_nonempty
    (type_bump h0 h1 g c D.metrizable_natTop (Sum.elim A A') (covers_sum hcov) (D.liftedTransitionsSmooth _))
    (type_boundary h0 h1 g c D.metrizable_natTop (Sum.elim A A') (covers_sum hcov) (D.liftedTransitionsSmooth _))
    (compact_solutionSet_gwSection h213 hJ h0 h1 hmono hlt g c D (Sum.elim A A') (covers_sum hcov) (estimates_sum hest hest'))
    (canonicalInput_gw h213 hJ h0 h1 hmono hlt g c D (Sum.elim A A') (covers_sum hcov) (estimates_sum hest hest') (coversSmoothPart_sum hA) hd)
  exact (count_eq_of_comp h213 hJ h0 h1 hmono hlt g c D A hcov hest hA (Sum.elim A A') Sum.inl rfl (covers_sum hcov)
    (estimates_sum hest hest') (coversSmoothPart_sum hA) hd hP hR hτ).trans
    (count_eq_of_comp h213 hJ h0 h1 hmono hlt g c D A' hcov' hest' hA' (Sum.elim A A') Sum.inr rfl (covers_sum hcov)
      (estimates_sum hest hest') (coversSmoothPart_sum hA) hd hP' hR hτ).symm

include h213 hmono hlt in
/-- **The multilinear form of Theorem 1.12 does not depend on the covering family** (positive index). -/
theorem isTypeInvariant_unique_of_covers {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ))
    {Φ Φ' : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ}
    (hΦ : IsTypeInvariant (gwOrientation hJ h0 h1 g c D A hcov hest hA) k Φ)
    (hΦ' : IsTypeInvariant (gwOrientation hJ h0 h1 g c D A' hcov' hest' hA') k Φ') : Φ = Φ' := by
  obtain ⟨P, hP⟩ := hΦ.nonempty
  obtain ⟨P', hP'⟩ := hΦ'.nonempty
  refine hΦ'.unique Φ ⟨P', hP', fun d α => ?_⟩
  refine Eq.trans ?_ (hΦ.integral_eq P hP d α)
  have h := integral_typeEv_eq_of_covers h213 hJ h0 h1 hmono hlt g c D A A' hcov hcov' hest hest' hA hA' hd hP hP'
    (τ := (closedPowProduct Homeomorph.ulift Homeomorph.ulift (k + 1) α).1) (closedPowProduct Homeomorph.ulift Homeomorph.ulift (k + 1) α).2
  refine Eq.trans ?_ (h.symm.trans ?_)
  · with_reducible exact congrArg P'.integral (gwProduct_eq_pullback h0 h1 g c D A' hcov' (k + 1) α)
  · with_reducible exact congrArg P.integral (gwProduct_eq_pullback h0 h1 g c D A hcov (k + 1) α).symm

include h213 hmono hlt in
/-- **The multilinear form of Theorem 1.12 does not depend on the covering family** (index `0`). -/
theorem isTypeInvariantZero_unique_of_covers (hd : IsExpectedIndex m J g c (0 : ℕ))
    {Φ Φ' : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ}
    (hΦ : IsTypeInvariantZero (gwOrientation hJ h0 h1 g c D A hcov hest hA) Φ)
    (hΦ' : IsTypeInvariantZero (gwOrientation hJ h0 h1 g c D A' hcov' hest' hA') Φ') : Φ = Φ' := by
  obtain ⟨P, hP⟩ := hΦ.nonempty
  obtain ⟨P', hP'⟩ := hΦ'.nonempty
  refine hΦ'.unique Φ ⟨P', hP', fun d α => ?_⟩
  refine Eq.trans ?_ (hΦ.count_eq P hP d α)
  have h := count_typeEv_eq_of_covers h213 hJ h0 h1 hmono hlt g c D A A' hcov hcov' hest hest' hA hA' hd hP hP'
    (τ := (closedPowProduct Homeomorph.ulift Homeomorph.ulift 0 α).1) (closedPowProduct Homeomorph.ulift Homeomorph.ulift 0 α).2
  refine Eq.trans ?_ (h.symm.trans ?_)
  · with_reducible exact congrArg P'.count (gwProduct_eq_pullback h0 h1 g c D A' hcov' 0 α)
  · with_reducible exact congrArg P.count (gwProduct_eq_pullback h0 h1 g c D A hcov 0 α).symm

end Final

end GWMemoir.General
