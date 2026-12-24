import GWMemoir.General.TransversalCentre
import GWMemoir.General.SphereDegreeOneKernel
import GWMemoir.General.ConstantTransversalPosition

/-!
# Transversality at all solutions, and the class of the identity of the sphere

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), Theorem 1.12,
§3.6 and Theorem 4.6.

Let `Q` be a closed symplectic manifold with a compatible `J`, and let `D_u` be onto for every `J`-holomorphic stable map of genus `g`, of
the class `c` and with `m` marked points (`IsRegularType`).  Then the linearization of the section `∂̄_J` is onto at every zero of the model
of every covering family `A`, also at the maps on surfaces with nodes, and the trivial multisection `λ = 0` is in general position.

The zero `y` belongs to a map `γ` in a family of `A`, and `γ` need not be the centre of this family.  We add to `A` a good family centred at
`γ`.  The model of `A` is included in the model of the larger covering by a strong bundle equivalence, and the image of `y` is isomorphic to
the centre of the new family, where the linearization is onto by `isLinSurjAt_typeModelObj_centre`.

## Main results

* `isLinSurjAt_of_sbe`: the linearization at `x` is onto if it is onto at the image of `x` under a strong bundle equivalence;
* `isHolomorphic_of_isZeroAt`: the maps which belong to the zeros are `J`-holomorphic and of type `(g, c)`;
* **`isLinSurjAt_of_isRegularType`**, **`isInGeneralPosition_of_isRegularType`**, **`exists_canonicalPerturbation_of_isRegularType`**: the
  statements for a general target;
* `isRegularType_sphereClass`, `isExpectedIndex_sphereClass`: the class `[id]` of `S²`, genus `0`, three marked points, index `6`;
* **`isLinSurjAt_sphereClass`**, **`isInGeneralPosition_sphereClass`**, **`exists_canonicalPerturbation_sphereClass`**: the statements for
  this class.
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

/-! ## 1. Strong bundle equivalences -/

section Equivalence

universe u

variable {M M' : SEP.{u}} {Ψ : M ⟶ M'} (hΨ : SEP.equivalences Ψ) {f : M.Obj → M.W} {f' : M'.Obj → M'.W}

include hΨ in
/-- **The linearization at `x` is onto if it is onto at `ψ(x)`**, for a strong bundle equivalence `Ψ` over `ψ` with `Ψ ∘ f = f' ∘ ψ`. -/
theorem isLinSurjAt_of_sbe (hF : M.E.IsScFredholmSectionFunctor f) (hF' : M'.E.IsScFredholmSectionFunctor f')
    (hc : ∀ x, (SEP.Hom.Φ Ψ).obj (f x) = f' ((SEP.Hom.ϕ Ψ).obj x)) {x : M.Obj} (hx : IsZeroAt M.P f x)
    (hx' : IsZeroAt M'.P f' ((SEP.Hom.ϕ Ψ).obj x)) (hL : M'.B.IsLinSurjAt f' ((SEP.Hom.ϕ Ψ).obj x)) : M.B.IsLinSurjAt f x := by
  have hpb := eq_pullback_of_comm hΨ hF.1.1.1 hF'.1.1.1 hc
  have h := sbe hΨ
  have hxs : x ∈ M.X.PObj.smoothSet := hF.2.mem_smoothSet_of_isZeroAt hx
  set p' := h.locPt x hxs
  have hp : p'.c.φ.source ⊆ h.locSet' x := restrPt_sub _ _ _ _
  refine isLinSurjAt_of_linZero ((h.locIso x).mpullPt p' hp (h.mem_locSet x) rfl) hF.2 hx fun k => ?_
  obtain ⟨k', rfl⟩ := ((h.locIso x).mcastK p' hp (h.mem_locSet x) rfl).surjective k
  obtain ⟨v, rfl⟩ := p'.linZero_surjective hF'.2 hx' hL k'
  refine ⟨(h.locIso x).mcastT p' hp (h.mem_locSet x) rfl v, Subtype.ext ?_⟩
  change scDeriv p'.c.U (((h.locIso x).transportChart p'.c hp).principal f ∘ r p'.c.R) p'.z v =
    scDeriv p'.c.U (p'.c.principal f' ∘ r p'.c.R) p'.z v
  have h2 := scDeriv_congr p'.c.relOpen.isScDomain (hF'.2.isScSmooth.isSc1_principal_comp_r p'.isChart)
    (f' := ((h.locIso x).transportChart p'.c hp).principal f ∘ r p'.c.R)
    (fun u hu => ((h.locIso x).principal_transportChart p'.c hp (h.eqOn_loc hpb hF'.2.isScSmooth.1 x) hF'.2.isScSmooth.1
      (p'.c.r_mem_O hu)).symm) p'.mem_U
  exact congrArg (fun T => T (v : p'.c.φ.model.E 0)) h2

end Equivalence

/-! ## 2. The zeros in the model for a general target -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] [Nontrivial E]
  {om : SymplecticForm E Q} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q} {m : ℕ}

/-- **The type `(g, c)` with `m` marked points is regular for `J`**: at every `J`-holomorphic stable map `u` of genus `g` and class `c`,
on a surface which may have nodes, the linearized operator `D_u` is onto, for all good data at `u`. -/
def IsRegularType (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (om : SymplecticForm E Q) (m : ℕ) (J : AlmostComplexStructure E Q) (g : ℤ)
    (c : Module.Dual ℝ (DeRhamH2 E Q)) : Prop :=
  ∀ (α : StableMap om m 3 (δ 0)) (D : GoodData α), α.IsHolomorphic J → HasInvariants h0 h1 g c α →
    Surjective ((linearizedCR J D.L D.centre.smooth).op D.centre 0)

section Zeros

variable (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  {TD : (goodUniformizers om m δ).TransitionData} {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A)

/-- The maps which belong to the zeros of the section of the model are solutions of the Cauchy–Riemann equation. -/
theorem isJHolMap_of_isZeroAt (hJ : IsCompatible om J) (i : TypeIndex h0 h1 g c hm A) (q : (A i.1).V.Space)
    (hy : IsZeroAt (typeModel h0 h1 g c hm A hcov hs).P (typeDbar h0 h1 g c hm A hcov hs) (typeModelObj h0 h1 g c hm A hcov hs i q)) :
    IsJHolMap J (fam (A i.1).hT (par q)).dom (fam (A i.1).hT (par q)).u := by
  have key : ∀ x : (typeModel h0 h1 g c hm A hcov hs).Obj, IsZeroAt (typeModel h0 h1 g c hm A hcov hs).P (typeDbar h0 h1 g c hm A hcov hs) x →
      stableCR J ((typeLabel om m δ hm).obj ((typeConstruction hm h0 h1 g c).modelObjMap (typeCover h0 h1 g c hm A hcov hs).base.Ψ x)) = 0 := fun x hx => by
    refine (typeCR_eq_zero_iff h0 h1 g c hm A hcov _).1 ?_
    have h := (modelSection_eq_fiberZero_iff _ _ _ x).1 hx
    refine Eq.trans ?_ h
    exact (g2cFibRep_dbar (type_cov hm A hcov) (typeT hm A) (typeConstruction hm h0 h1 g c)
      (typeLU_mem hm A) (type_trans hm A hs) (typeSec hm A) 2 (δ 0) _).symm
  exact (stableCR_eq_zero_iff_isJHolMap hJ le_rfl h0 h1).1 (key _ hy)

/-- **The maps which belong to the zeros are `J`-holomorphic**, also at the nodal points, and of type `(g, c)`. -/
theorem isHolomorphic_of_isZeroAt (hJ : IsCompatible om J) (i : TypeIndex h0 h1 g c hm A) (q : (A i.1).V.Space)
    (hy : IsZeroAt (typeModel h0 h1 g c hm A hcov hs).P (typeDbar h0 h1 g c hm A hcov hs) (typeModelObj h0 h1 g c hm A hcov hs i q)) :
    (fam (A i.1).hT (par q)).IsHolomorphic J ∧ HasInvariants h0 h1 g c (fam (A i.1).hT (par q)) :=
  ⟨(isJHolMap_of_isZeroAt h0 h1 g c hm A hcov hs hJ i q hy).isHolomorphic, i.2 q⟩

set_option maxHeartbeats 1600000 in -- the two models are unfolded several times
include hcov in
/-- **A zero which is isomorphic to a centre of a larger covering**: let `A = B ∘ f` be a covering subfamily of `B`, let `y` be a zero of the
section in the model of `A`, and let the map of `y` be isomorphic to the centre of the family `B_j`.  If the operator `D_u` at this centre is
onto, the linearization at `y` is onto. -/
theorem isLinSurjAt_of_iso_centre {κ' : Type} (f : κ' → κ)
    (hcov' : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ') (x : (A (f i)).V.Space), Nonempty (StableMap.Iso γ (fam (A (f i)).hT (par x))))
    (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (i : TypeIndex h0 h1 g c hm fun i => A (f i)) (q : (A (f i.1)).V.Space)
    (hy : IsZeroAt (typeModel h0 h1 g c hm (fun i => A (f i)) hcov' fun i j => hs (f i) (f j)).P
      (typeDbar h0 h1 g c hm (fun i => A (f i)) hcov' fun i j => hs (f i) (f j))
      (typeModelObj h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) i q))
    (j : κ) (φ : StableMap.Iso (fam (A (f i.1)).hT (par q)) (fam (A j).hT (par (centrePt (A j).V)))) (hu : (A j).α.IsHolomorphic J)
    (hD : Surjective ((linearizedCR J (A j).D.L (A j).D.centre.smooth).op (A j).D.centre 0)) :
    (typeModel h0 h1 g c hm (fun i => A (f i)) hcov' fun i j => hs (f i) (f j)).B.IsLinSurjAt
      (typeDbar h0 h1 g c hm (fun i => A (f i)) hcov' fun i j => hs (f i) (f j))
      (typeModelObj h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) i q) := by
  have hj : ∀ p : (A j).V.Space, HasInvariants h0 h1 g c (fam (A j).hT (par p)) := fun p =>
    (hasInvariants_of_family (A j).hT (par p)).2 ((hasInvariants_of_iso_family (A j).hT (par (centrePt (A j).V)) φ).1 (i.2 q))
  let j' : TypeIndex h0 h1 g c hm A := ⟨j, hj⟩
  have hF := isFredholmFunctor_typeDbar h0 h1 g c hm A hcov hs hest
  obtain ⟨z0, zL⟩ := isLinSurjAt_typeModelObj_centre h0 h1 g c hm A hcov hs j' hF.2.isScSmooth hu hD
  obtain ⟨σ, h2, h3⟩ := exists_mor_typeModel h0 h1 g c hm A hcov hs j' (typeIndexMap h0 h1 g c hm A f i) (centrePt (A j).V) q φ.symm
  exact isLinSurjAt_of_sbe (equivalences_typeModelMap h0 h1 g c hm A f hcov hcov' hs)
    (isFredholmFunctor_typeDbar h0 h1 g c hm (fun i => A (f i)) hcov' (fun i j => hs (f i) (f j)) fun i => hest (f i)) hF
    (typeModelMap_typeDbar h0 h1 g c hm A f hcov hcov' hs) hy (isZeroAt_of_mor hF σ h2 h3 z0)
    (isLinSurjAt_of_mor hF σ h2 h3 (hF.2.mem_smoothSet_of_isZeroAt z0) z0 zL)

end Zeros

/-! ## 3. General position for a regular type -/

section Regular

variable (hJ : IsCompatible om J) (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
  {g : ℤ} {c : Module.Dual ℝ (DeRhamH2 E Q)} (hreg : IsRegularType h0 h1 om m J g c)
  (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)

set_option maxHeartbeats 1600000 in -- the two models are unfolded several times
include hJ hmono hlt hreg hest in
/-- **The linearization of `∂̄_J` is onto at every zero in the model of every covering**, for a regular type.  The surface of the zero may
have nodes. -/
theorem isLinSurjAt_of_isRegularType (y : (typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).Obj)
    (hy : IsZeroAt (typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).P (typeDbar h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)) y) :
    (typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).B.IsLinSurjAt (typeDbar h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)) y := by
  obtain ⟨i, q, rfl⟩ : ∃ i q, y = typeModelObj h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) i q := ⟨y.1.down, y.2, rfl⟩
  have hol := isJHolMap_of_isZeroAt h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hJ i q hy
  obtain ⟨G, hG, hR, o, hT, V, -, -, hE, ⟨φ⟩⟩ := exists_liftedChart_centre_isComplex (theorem_2_13 Unit) h0 hmono hlt J hol.contMDiff
    (fun _ => univ) fun _ _ _ _ => ⟨isOpen_univ, mem_univ _⟩
  let C : LiftedChart om m δ J := ⟨_, G, hG.short, hR, o, _, Neck.isCutoff_stdCutoff, hT, V⟩
  let A' : Unit → LiftedChart om m δ J := fun _ => C
  have hest' : ∀ i, (A' i).V.CRSectionEstimates (A' i).short := fun _ => hE
  exact isLinSurjAt_of_iso_centre h0 h1 g c D.metrizable_natTop (Sum.elim A A') (covers_sum hcov) (D.liftedTransitionsSmooth _) Sum.inl hcov
    (estimates_sum hest hest') i q hy (Sum.inr ()) φ hol.isHolomorphic (hreg _ G hol.isHolomorphic (i.2 q))

variable (hA : CoversSmoothPart hJ.isTame A)

include hmono hlt hreg in
/-- **The trivial multisection is in general position to `∂̄_J`**, for a regular type. -/
theorem isInGeneralPosition_of_isRegularType :
    IsInGeneralPosition (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.S.A (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.F
      (zeroMultisection (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.S.A) :=
  isInGeneralPosition_zeroMultisection (A := (typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A))) (isFredholmFunctor_typeDbar h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest)
    (degIndex_eq_zero_of_boundary_eq_empty (type_boundary h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A))
      (S := g2cStructure (isZhou_type D.metrizable_natTop) (isEffective_type D.metrizable_natTop) _ _ _) rfl)
    (isLinSurjAt_of_isRegularType hJ h0 h1 hmono hlt hreg D A hcov hest)

include hmono hlt hreg in
/-- **The solution set of `∂̄_J` with the canonical orientation is a canonical perturbation**, with the multisection `λ = 0`, for a regular
type of index `k + 1`. -/
theorem exists_canonicalPerturbation_of_isRegularType {k : ℕ} (hk : IsExpectedIndex m J g c (k + 1 : ℕ)) :
    ∃ M : ModelSolutionSet (gwOrientation hJ h0 h1 g c D A hcov hest hA).a k, M.Λ = zeroMultisection (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.S.A ∧
      IsCanonicalFor M.Λ (gwOrientation hJ h0 h1 g c D A hcov hest hA).hF.2 (gwOrientation hJ h0 h1 g c D A hcov hest hA).hsec (gwOrientation hJ h0 h1 g c D A hcov hest hA).o (k + 1) M.T ∧ M.toOrientedPerturbation (gwOrientation hJ h0 h1 g c D A hcov hest hA).ha ∈ canonicalPerturbations (gwOrientation hJ h0 h1 g c D A hcov hest hA) k := by
  have hgp := isInGeneralPosition_of_isRegularType hJ h0 h1 hmono hlt hreg D A hcov hest hA
  have H : CanonicalInput_all (gwOrientation hJ h0 h1 g c D A hcov hest hA) (k + 1) :=
    canonicalInput_gwOrientation h0 h1 g c D hJ A hcov hest hA hmono hlt hk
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

end Regular

/-! ## 4. The class of the identity of the sphere -/

section Sphere

/-- **The class `[id]` of `S²`, genus `0` and three marked points, is regular for the standard complex structure.** -/
theorem isRegularType_sphereClass (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) : IsRegularType h0 h1 omS2 3 jStd 0 sphereClass :=
  fun _ D hu hα => D.surjective_op_of_sphereClass hu hα

/-- The index for the class `[id]`, genus `0` and three marked points is `6`. -/
theorem isExpectedIndex_sphereClass : IsExpectedIndex 3 jStd 0 sphereClass (5 + 1 : ℕ) :=
  (isGromovWittenIndex_iff isCompatible_jStd 6).1 isGromovWittenIndex_sphereClass

variable (hJ : IsCompatible omS2 jStd) (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
  (D : PolyfoldData (goodUniformizers omS2 3 δ) (goodCS omS2 3 δ)) {κ : Type} (A : κ → LiftedChart omS2 3 δ jStd)
  (hcov : ∀ γ : StableMap omS2 3 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A)

include hmono hlt hest in
/-- **The linearization of `∂̄_J` is onto at every zero**, for the class `[id]` of `S²`, genus `0` and three marked points, in the model of
every covering; the surface of the zero may have nodes. -/
theorem isLinSurjAt_sphereClass (y : (typeModel h0 h1 0 sphereClass D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).Obj)
    (hy : IsZeroAt (typeModel h0 h1 0 sphereClass D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).P (typeDbar h0 h1 0 sphereClass D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)) y) :
    (typeModel h0 h1 0 sphereClass D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).B.IsLinSurjAt (typeDbar h0 h1 0 sphereClass D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)) y :=
  isLinSurjAt_of_isRegularType isCompatible_jStd h0 h1 hmono hlt (isRegularType_sphereClass h0 h1) D A hcov hest y hy

include hmono hlt in
/-- **The trivial multisection is in general position to `∂̄_J`** for the class `[id]` of `S²`. -/
theorem isInGeneralPosition_sphereClass :
    IsInGeneralPosition (gwOrientation hJ h0 h1 0 sphereClass D A hcov hest hA).a.S.A (gwOrientation hJ h0 h1 0 sphereClass D A hcov hest hA).a.F
      (zeroMultisection (gwOrientation hJ h0 h1 0 sphereClass D A hcov hest hA).a.S.A) :=
  isInGeneralPosition_of_isRegularType hJ h0 h1 hmono hlt (isRegularType_sphereClass h0 h1) D A hcov hest hA

include hmono hlt in
/-- **The solution set of `∂̄_J` for the class `[id]` of `S²` with the canonical orientation is a canonical perturbation**, with the
multisection `λ = 0`; its dimension is `6 = 5 + 1`. -/
theorem exists_canonicalPerturbation_sphereClass :
    ∃ M : ModelSolutionSet (gwOrientation hJ h0 h1 0 sphereClass D A hcov hest hA).a 5, M.Λ = zeroMultisection (gwOrientation hJ h0 h1 0 sphereClass D A hcov hest hA).a.S.A ∧
      IsCanonicalFor M.Λ (gwOrientation hJ h0 h1 0 sphereClass D A hcov hest hA).hF.2 (gwOrientation hJ h0 h1 0 sphereClass D A hcov hest hA).hsec (gwOrientation hJ h0 h1 0 sphereClass D A hcov hest hA).o (5 + 1) M.T ∧ M.toOrientedPerturbation (gwOrientation hJ h0 h1 0 sphereClass D A hcov hest hA).ha ∈ canonicalPerturbations (gwOrientation hJ h0 h1 0 sphereClass D A hcov hest hA) 5 :=
  exists_canonicalPerturbation_of_isRegularType hJ h0 h1 hmono hlt (isRegularType_sphereClass h0 h1) D A hcov hest hA isExpectedIndex_sphereClass

end Sphere

end GWMemoir.General
