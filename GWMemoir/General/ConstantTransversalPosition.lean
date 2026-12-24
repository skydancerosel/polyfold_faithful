import GWMemoir.General.ConstantTransversalZeros
import GWMemoir.General.ConstantIntegralSymplectic
import GWMemoir.General.JFamilyArcs
import GWMemoir.TorusInvariantPert

/-!
# The solution set of the constant maps: general position and orientation

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), Theorem 1.12 and
Section 5.11, for the class `0`, genus `0` and three marked points.  The zeros of `∂̄_J` are the constant maps `[S², e₀, e₁, e₂, q]`.

* `isExpectedIndex_constant`: the index is `dim Q`;
* **`hasKernelFrame_gwOrientation`**: at every zero `y` the linearization is onto, `d ev_l` maps its kernel isomorphically to `T_qQ`,
  `q = ev_l(y)`, and the orientation of the kernel given by `gwOrientation` is carried to the complex orientation of `(T_qQ, J(q))`.  This is
  derived from `typeOrientation_isComplexAt`;
* **`isLinSurjAt_zero`**, **`isInGeneralPosition_zero`**: the trivial multisection `λ = 0` is in general position;
* **`exists_canonicalPerturbation_zero`**: the solution set with `λ = 0` and the canonical orientation is a canonical perturbation;
* **`bijOn_imageVec_zero`**: the tangent spaces of the solution set are mapped bijectively to the tangent spaces of `Q` by `d ev_l`;
* **`isPos_orTangent_zero`**, **`isPos_orTangent_zero_iff_symplectic`**: a frame of the tangent space is positive for the canonical
  orientation if and only if its image under `d ev_l` is a positive basis for the complex orientation given by `J`, that is, for the
  orientation of `Q` by `ω`.

The statements are proved for `gwOrientation … g c` with `g = 0` and `c = 0` as hypotheses.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization Polyfold.MPolyfold
open Polyfold.GCT Polyfold.GCT.VectorBundle
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GWMemoir GoodData GoodData.UniformizingDomain LiftedChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] [Nontrivial E]
  {om : SymplecticForm E Q} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}

/-- **The index for the class `0`, genus `0` and three marked points is `dim Q`.** -/
theorem isExpectedIndex_constant (J : AlmostComplexStructure E Q) {g : ℤ} {c : Module.Dual ℝ (DeRhamH2 E Q)} (hg0 : g = 0) (hc0 : c = 0) :
    IsExpectedIndex 3 J g c (finrank ℝ E : ℕ) := by
  subst hg0 hc0
  have h : chernNumber J 0 = 0 := rfl
  rw [IsExpectedIndex, h]
  push_cast
  ring

/-- **The vectors `w` form a basis which is positive for the complex orientation** of the complex vector space `(V, JV)`. -/
def IsComplexPositive {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {JV : Module.End ℝ V} (hJ : JV * JV = -1) {n : ℕ}
    (w : Fin n → V) : Prop :=
  ∃ (hn : n = finrank ℝ V) (hw : LinearIndependent ℝ w),
    rayOfNeZero ℝ (Polyfold.wedge w hn) ((wedge_ne_zero_iff hn).2 hw) = p1orcRay JV hJ

variable (hJ : IsCompatible om J) (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
  {g : ℤ} (hg0 : g = 0) {c : Module.Dual ℝ (DeRhamH2 E Q)} (hc0 : c = 0)
  (D : PolyfoldData (goodUniformizers om 3 δ) (goodCS om 3 δ)) {κ : Type} (A : κ → LiftedChart om 3 δ J)
  (hcov : ∀ γ : StableMap om 3 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A)

/-! ## 1. The kernel and its orientation -/

include hmono hlt hg0 hc0 in
/-- **The kernel of the linearization at a zero `y` is `(T_qQ, J(q))`, `q = ev_l(y)`, with its complex orientation**: the linearization
of `∂̄_J` at `y` is onto, `d ev_l` maps its kernel isomorphically to `T_qQ`, and the orientation of the kernel given by the orientation of
the section corresponds to the complex orientation of `T_qQ`. -/
theorem hasKernelFrame_gwOrientation {y : (typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).Obj} (hys : y ∈ (typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).X.PObj.smoothSet) (hy : IsZeroAt (typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).P (typeDbar h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)) y) (l : Fin 3) :
    HasKernelFrame (A := (typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A))) (f := (typeDbar h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A))) (isFredholmFunctor_typeDbar h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest) (gwOrientation hJ h0 h1 g c D A hcov hest hA).o hys (imageVec Homeomorph.ulift.{1} (isScSmoothMap_typeModelEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) l))
      (p1orcRay _ (almostComplex_sq J (typeModelEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) y l))) :=
  hasKernelFrame_of_isTypeComplex h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hg0 hc0 hest hJ hA
    (isIndexAt_gwSection (theorem_2_13 Unit) h0 h1 hmono hlt g c D A hcov hest (isExpectedIndex_constant J hg0 hc0) (O := (gwOrientation hJ h0 h1 g c D A hcov hest hA)) rfl)
    (gwOrientation hJ h0 h1 g c D A hcov hest hA).isOrientation.2
    (typeOrientation_isComplexAt h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hJ.isTame (fun _ _ h => let ⟨V, _, hV⟩ := D.T_germ h; ⟨V, hV⟩) hA hest) hys hy l

/-! ## 2. General position and the canonical perturbation -/

include hest hmono hlt hA hg0 hc0 in
/-- **The linearization of `∂̄_J` is onto at every zero.** -/
theorem isLinSurjAt_zero (y : (typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).Obj) (hy : IsZeroAt (typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).P (typeDbar h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)) y) : (typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).B.IsLinSurjAt (typeDbar h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)) y :=
  (hasKernelFrame_gwOrientation hJ h0 h1 hmono hlt hg0 hc0 D A hcov hest hA ((isFredholmFunctor_typeDbar h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).2.mem_smoothSet_of_isZeroAt hy) hy 0).isLinSurjAt

include hmono hlt hg0 hc0 in
/-- **The trivial multisection is in general position to `∂̄_J`.** -/
theorem isInGeneralPosition_zero : IsInGeneralPosition (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.S.A (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.F (zeroMultisection (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.S.A) :=
  isInGeneralPosition_zeroMultisection (A := (typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A))) (isFredholmFunctor_typeDbar h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest)
    (degIndex_eq_zero_of_boundary_eq_empty (type_boundary h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A))
      (S := g2cStructure (isZhou_type D.metrizable_natTop) (isEffective_type D.metrizable_natTop) _ _ _) rfl)
    (isLinSurjAt_zero hJ h0 h1 hmono hlt hg0 hc0 D A hcov hest hA)

include hmono hlt hg0 hc0 in
/-- **The solution set of `∂̄_J` with the canonical orientation is a canonical perturbation**, with the multisection `λ = 0`: the trivial
multisection is controlled by every pair `(n, U)` controlling compactness and it is in general position. -/
theorem exists_canonicalPerturbation_zero {k : ℕ} (hk : finrank ℝ E = k + 1) :
    ∃ M : ModelSolutionSet (gwOrientation hJ h0 h1 g c D A hcov hest hA).a k, M.Λ = zeroMultisection (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.S.A ∧
      IsCanonicalFor M.Λ (gwOrientation hJ h0 h1 g c D A hcov hest hA).hF.2 (gwOrientation hJ h0 h1 g c D A hcov hest hA).hsec (gwOrientation hJ h0 h1 g c D A hcov hest hA).o (k + 1) M.T ∧ M.toOrientedPerturbation (gwOrientation hJ h0 h1 g c D A hcov hest hA).ha ∈ canonicalPerturbations (gwOrientation hJ h0 h1 g c D A hcov hest hA) k := by
  have hgp := isInGeneralPosition_zero hJ h0 h1 hmono hlt hg0 hc0 D A hcov hest hA
  have H : CanonicalInput_all (gwOrientation hJ h0 h1 g c D A hcov hest hA) (k + 1) :=
    canonicalInput_gwOrientation h0 h1 g c D hJ A hcov hest hA hmono hlt (hk ▸ isExpectedIndex_constant J hg0 hc0)
  have hbump := gw_bump h0 h1 g c D A hcov
  have hbd := gw_boundary h0 h1 g c D A hcov
  obtain ⟨P, hP⟩ := admissiblePerturbations_nonempty hbump hbd
    (compact_solutionSet_gwSection (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D A hcov hest) H
  obtain ⟨⟨n, U, hc, -⟩, -⟩ := admissiblePerturbations_subset hP
  have htr : IsTransversal (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.F (zeroMultisection (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.S.A) :=
    hgp.isTransversal (gwOrientation hJ h0 h1 g c D A hcov hest hA).hF (isScPlusMultisection_zeroMultisection _)
  refine ⟨ModelSolutionSet.ofRegular (trivialPerturbation hbump hbd hc.1 hc.2.1 hc (gwOrientation hJ h0 h1 g c D A hcov hest hA) H htr), rfl,
    trivialPerturbation_isCanonical hbump hbd hc.1 hc.2.1 hc (gwOrientation hJ h0 h1 g c D A hcov hest hA) H htr,
    ⟨n, U, hc, trivialSolutionSet_isAdmissible hbump hbd hc.1 hc.2.1 hc (gwOrientation hJ h0 h1 g c D A hcov hest hA) H htr hgp⟩,
    ModelSolutionSet.ofRegular (trivialPerturbation hbump hbd hc.1 hc.2.1 hc (gwOrientation hJ h0 h1 g c D A hcov hest hA) H htr),
    trivialPerturbation_isCanonical hbump hbd hc.1 hc.2.1 hc (gwOrientation hJ h0 h1 g c D A hcov hest hA) H htr, rfl⟩

/-! ## 3. The tangent spaces of the solution set -/

section Sheets

variable {x y : (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.S.A.Obj} (K : KernelBranching (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.S.A (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.F (zeroMultisection (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.S.A) x) {i : K.ι}

/-- The points of the sheets of the solution set are zeros. -/
theorem isZeroAt_of_mem_sheet (hy : y ∈ K.M i) : IsZeroAt (typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).P (typeDbar h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)) y := p1k_isZeroAt K hy

include hmono hlt hg0 hc0 in
/-- **The tangent space of the solution set at `y` is mapped bijectively to `T_qQ`**, `q = ev_l(y)`, by `d ev_l`. -/
theorem bijOn_imageVec_zero (hy : y ∈ K.M i) (l : Fin 3) :
    BijOn (imageVec Homeomorph.ulift.{1} (isScSmoothMap_typeModelEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) l)) ((typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).X.PObj.submanifoldTangent (K.M i) y) univ :=
  have hy0 := isZeroAt_of_mem_sheet hJ h0 h1 D A hcov hest hA K hy
  (hasKernelFrame_gwOrientation hJ h0 h1 hmono hlt hg0 hc0 D A hcov hest hA ((isFredholmFunctor_typeDbar h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).2.mem_smoothSet_of_isZeroAt hy0) hy0 l).bijOn K hy

include hmono hlt hg0 hc0 in
/-- **The canonical orientation of the solution set is the complex orientation of `T_qQ` under `d ev_l`.** -/
theorem isPos_orTangent_zero (hy : y ∈ K.M i) (l : Fin 3) {n : ℕ} (v : Fin n → (typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).X.PObj.TangentSpace) :
    (K.orTangent (gwOrientation hJ h0 h1 g c D A hcov hest hA).hF.2 (gwOrientation hJ h0 h1 g c D A hcov hest hA).hsec (gwOrientation hJ h0 h1 g c D A hcov hest hA).o i y).IsPos v ↔ (∀ j, v j ∈ (typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).X.PObj.submanifoldTangent (K.M i) y) ∧
      IsComplexPositive (almostComplex_sq J (typeModelEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) y l))
        fun j => imageVec Homeomorph.ulift.{1} (isScSmoothMap_typeModelEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) l) (v j) :=
  have hy0 := isZeroAt_of_mem_sheet hJ h0 h1 D A hcov hest hA K hy
  (hasKernelFrame_gwOrientation hJ h0 h1 hmono hlt hg0 hc0 D A hcov hest hA ((isFredholmFunctor_typeDbar h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).2.mem_smoothSet_of_isZeroAt hy0) hy0 l).isPos_iff (gwOrientation hJ h0 h1 g c D A hcov hest hA).hsec K hy v

include hmono hlt hg0 hc0 in
/-- **The canonical orientation of the solution set is the orientation of `Q` by `ω` under `d ev_l`**: a frame `v` of the tangent space at `y`
is positive if and only if `d ev_l(v)` is a positive basis of `T_qQ`. -/
theorem isPos_orTangent_zero_iff_symplectic {d : ℕ} (hd : 2 * d = finrank ℝ E) (hy : y ∈ K.M i) (l : Fin 3)
    {v : Fin (2 * d) → (typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).X.PObj.TangentSpace} (hv : ∀ j, v j ∈ (typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).X.PObj.submanifoldTangent (K.M i) y) :
    (K.orTangent (gwOrientation hJ h0 h1 g c D A hcov hest hA).hF.2 (gwOrientation hJ h0 h1 g c D A hcov hest hA).hsec (gwOrientation hJ h0 h1 g c D A hcov hest hA).o i y).IsPos v ↔
      IsPositiveBasis (tangentOrToModel (symplecticOrientation om hd (typeModelEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) y l)))
        fun j => imageVec Homeomorph.ulift.{1} (isScSmoothMap_typeModelEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) l) (v j) := by
  refine (isPos_orTangent_zero hJ h0 h1 hmono hlt hg0 hc0 D A hcov hest hA K hy l v).trans (Iff.trans ?_
    (isPositiveBasis_symplecticOrientation_iff hJ _ (almostComplex_sq J (typeModelEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) y l)) hd _).symm)
  exact ⟨fun h => ⟨h.2.2.choose, h.2.2.choose_spec⟩, fun h => ⟨hv, hd, h.choose, h.choose_spec⟩⟩

end Sheets

end GWMemoir.General
