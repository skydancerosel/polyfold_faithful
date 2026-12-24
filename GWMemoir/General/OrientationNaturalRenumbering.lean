import GWMemoir.General.RenumberingSmoothPart
import GWMemoir.General.RenumberingForms
import GWMemoir.General.IndependenceCovers

/-!
# The orientation and the renumbering of the marked points

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), §1.2,
Theorem 1.12 (the symmetry of the invariants in the marked points), §3.6 and Chapter 5.

Let `σ` be a permutation of the numbers of the marked points.  The lifted uniformizing family `A^σ` has the parameters and the
sections of `A`; only the numbering of the marked points of the maps is changed.  The complex structures of the tangent spaces
and of the fibres, by which the Cauchy–Riemann section is oriented at the maps on surfaces without nodes, do not depend on the
numbering.  Hence a strong bundle equivalence between the models for the families `A_i` and `A_i^σ` which is the identity on the
parameters and on the forms carries the orientation of `∂̄_J` to the orientation of `∂̄_J`.

## Main results

* **`tangentJ_permuted`**: the complex structures `J_p` of the tangent spaces for `D` and `D^σ` agree;
* **`permutedForms_jForm`**: the identity `F → F^σ` is complex linear; `permutedFormsEquiv`: it is an isomorphism;
* `RenumberingFunctor`: a strong bundle equivalence between the models for `A_i` and `A_i^σ` over the identity of the parameters;
* **`typeOrientation_eq_pullOr_renumbering`**: the orientations correspond at the points at which they are the complex ones;
* **`renumberingEquivalence`**: the equivalence of the oriented data for `A_i` and for `A_i^σ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace CategoryTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization Polyfold.StrongPolyfoldBundleStructure
open Polyfold.GCT Polyfold.GCT.VectorBundle
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GWMemoir GoodData GoodData.UniformizingDomain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} (σ : Equiv.Perm (Fin m)) {J : AlmostComplexStructure E Q}

/-! ## 1. The complex structures of the tangent spaces and of the fibres -/

section Structures

variable {α : StableMap om m 3 (δ 0)} (D : GoodData α)

set_option maxHeartbeats 2000000 in -- the good data are unfolded
theorem finitePart_permuted (x : D.ParSp 0) : (permutedData σ D).finitePart x = D.finitePart x := rfl

set_option maxHeartbeats 2000000 in -- the good data are unfolded
theorem kerOp_permuted (p x : D.ParSp 0) : (permutedData σ D).kerOp J p x = D.kerOp J p x := rfl

set_option maxHeartbeats 2000000 in -- the good data are unfolded
theorem partJ_permuted (hJ : IsTame om J) (w : (α.dom.nodes → ℂ) × D.family.𝔡.E × D.ConstrValues) :
    (permutedData σ D).partJ ((permutedData σ D).constrJ hJ) w = D.partJ (D.constrJ hJ) w := rfl

set_option maxHeartbeats 2000000 in -- the good data are unfolded
private theorem rightInverse_permuted (w : (α.dom.nodes → ℂ) × D.family.𝔡.E × D.ConstrValues) :
    (permutedData σ D).exists_rightInverse_finitePart.choose w = D.exists_rightInverse_finitePart.choose w := rfl

set_option maxHeartbeats 2000000 in -- the good data are unfolded
/-- **The complex structures `J_p` of the tangent spaces do not depend on the numbering of the marked points.** -/
theorem tangentJ_permuted (hJ : IsTame om J) (p x : D.ParSp 0) : (permutedData σ D).tangentJ hJ p x = D.tangentJ hJ p x := by
  have e1 := finitePart_permuted σ D x
  have e2 := rightInverse_permuted σ D (D.finitePart x)
  have e3 := partJ_permuted σ D hJ (D.finitePart x)
  have e4 := rightInverse_permuted σ D (D.partJ (D.constrJ hJ) (D.finitePart x))
  have e5 := kerOp_permuted (J := J) σ D p (x - D.exists_rightInverse_finitePart.choose (D.finitePart x))
  have h1 := tangentField_apply (D := permutedData σ D) (J := J) ((permutedData σ D).partJ ((permutedData σ D).constrJ hJ)) p x
  have h2 := tangentField_apply (D := D) (J := J) (D.partJ (D.constrJ hJ)) p x
  refine h1.trans (Eq.trans ?_ h2.symm)
  refine congrArg₂ (fun a b : D.ParSp 0 => a + b) (Eq.trans ?_ e5) (Eq.trans ?_ e4)
  · exact congrArg (fun w : D.ParSp 0 => (permutedData σ D).kerOp J p (show D.ParSp 0 from x - w))
      ((congrArg (permutedData σ D).exists_rightInverse_finitePart.choose e1).trans e2)
  · exact congrArg (permutedData σ D).exists_rightInverse_finitePart.choose ((congrArg _ e1).trans e3)

/-- **The identity `F → F^σ` is complex linear.** -/
theorem permutedForms_jForm (ξ : D.Fu J 0) :
    permutedForms σ D J 0 (D.centre.jForm (D.isMatched_JJ J) 0 ξ) =
      (permutedData σ D).centre.jForm ((permutedData σ D).isMatched_JJ J) 0 (permutedForms σ D J 0 ξ) := by
  refine (permutedData σ D).centre.form_injective (JJ := (permutedData σ D).JJ J) (funext fun y => ?_)
  refine (congrFun (formOf_permutedForms σ D (D.centre.jForm (D.isMatched_JJ J) 0 ξ)) y).trans ?_
  refine (D.centre.form_jForm (D.isMatched_JJ J) ξ y).trans (Eq.trans ?_
    ((permutedData σ D).centre.form_jForm ((permutedData σ D).isMatched_JJ J) (permutedForms σ D J 0 ξ) y).symm)
  exact congrArg (fun T : E2 →L[ℝ] E => (J.J (α.u y)).comp T) (congrFun (formOf_permutedForms σ D ξ) y).symm

/-- The identity `F → F^σ` as an isomorphism. -/
def permutedFormsEquiv : D.Fu J 0 ≃L[ℝ] (permutedData σ D).Fu J 0 :=
  ContinuousLinearEquiv.equivOfInverse (permutedForms σ D J 0) (unpermutedForms σ D J 0)
    (unpermutedForms_permutedForms σ D) (permutedForms_unpermutedForms σ D)

end Structures

/-! ## 2. The orientations correspond -/

variable [T2Space Q]
  (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hcov' : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (permutedChart σ (A i)).V.Space),
    Nonempty (StableMap.Iso γ (fam (permutedChart σ (A i)).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A) (hs' : LiftedTransitionsSmooth TD fun i => permutedChart σ (A i))

/-- **A strong bundle equivalence between the models for the families `A_i` and `A_i^σ` over the identity of the parameters**: in the
charts it is `(q, ξ) ↦ (q, ξ)`, and it carries `∂̄_J` to `∂̄_J`. -/
structure RenumberingFunctor where
  /-- the families `A_i^σ` have the type of the families `A_i` -/
  hι : ∀ (i : TypeIndex h0 h1 g c hm A) (q), (liftedLU hm (fun i => permutedChart σ (A i)) i.1).obj q ∈ typeObj om m h0 h1 g c
  /-- the functor -/
  Ψ : typeModel h0 h1 g c hm A hcov hs ⟶ typeModel h0 h1 g c hm (fun i => permutedChart σ (A i)) hcov' hs'
  isEquivalence : SEP.equivalences Ψ
  comm : ∀ x, (SEP.Hom.Φ Ψ).obj (typeDbar h0 h1 g c hm A hcov hs x) =
    typeDbar h0 h1 g c hm (fun i => permutedChart σ (A i)) hcov' hs' ((SEP.Hom.ϕ Ψ).obj x)
  obj : ∀ (i : TypeIndex h0 h1 g c hm A) (q : (A i.1).V.Space),
    (SEP.Hom.ϕ Ψ).obj (typeModelObj h0 h1 g c hm A hcov hs i q) =
      typeModelObj h0 h1 g c hm (fun i => permutedChart σ (A i)) hcov' hs' ⟨i.1, hι i⟩ (permutedPoint σ (A i.1) q)
  fibre : ∀ (i : TypeIndex h0 h1 g c hm A) (q : (A i.1).V.Space)
    (w : (typeModel h0 h1 g c hm A hcov hs).P ⁻¹' {typeModelObj h0 h1 g c hm A hcov hs i q}),
    ((typeModelChart h0 h1 g c hm (fun i => permutedChart σ (A i)) hcov' hs' ⟨i.1, hι i⟩).toPartialEquiv ((SEP.Hom.Φ Ψ).obj w)).2 =
      permutedForms σ (A i.1).D J 0 ((typeModelChart h0 h1 g c hm A hcov hs i).toPartialEquiv w).2

variable {σ h0 h1 g c hm A hcov hcov' hs hs'}

section Orientation

variable (R : RenumberingFunctor σ h0 h1 g c hm A hcov hcov' hs hs') (hJ : IsTame om J)
  (hTD : ∀ (Ψ Ψ' : (goodUniformizers om m δ).Unif) (h : Ψ.1.Trans Ψ'.1),
    ∃ V, TransGerm (goodUniformizers om m δ) (goodCS om m δ) Ψ Ψ' h V (TD.map Ψ Ψ' h))
  (hA : CoversSmoothPart hJ A) (hA' : CoversSmoothPart hJ fun i => permutedChart σ (A i))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)
  (hest' : ∀ i, (permutedChart σ (A i)).V.CRSectionEstimates (permutedChart σ (A i)).short) [Nontrivial E]

local notation "Aσ" => fun i => permutedChart σ (A i)
local notation "O₁" => typeOrientation h0 h1 g c hm A hcov hs hJ hTD hA hest
local notation "O₂" => typeOrientation h0 h1 g c hm Aσ hcov' hs' hJ hTD hA' hest'
local notation "𝔠" => typeModelChart h0 h1 g c hm A hcov hs
local notation "𝔠'" => typeModelChart h0 h1 g c hm Aσ hcov' hs'

/-- The number of the family `A_i^σ`. -/
abbrev RenumberingFunctor.idx (i : TypeIndex h0 h1 g c hm A) : TypeIndex h0 h1 g c hm Aσ := ⟨i.1, R.hι i⟩

set_option maxHeartbeats 3200000 in -- the two models are unfolded several times
/-- **The orientations of `∂̄_J` for the families `A_i` and `A_i^σ` correspond** at the points at which they are the complex ones. -/
theorem typeOrientation_eq_pullOr_renumbering (i : OrientedIndex h0 h1 g c hm A)
    {x : (typeModel h0 h1 g c hm A hcov hs).Obj} (hx : x ∈ (𝔠 i.1).φ.source)
    (hS : (𝔠 i.1).φ x ∈ typeOrientedSet h0 h1 g c hm A i.1 hJ)
    (hxs : x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet) :
    (O₁).o x hxs = (sbe R.isEquivalence).pullOr (O₁).hF (O₂).hF
      (eq_pullback_of_comm R.isEquivalence (O₁).hF.1.1.1 (O₂).hF.1.1.1 R.comm) (O₁).hsec (O₂).hsec (O₂).o x hxs := by
  obtain ⟨q, rfl⟩ := exists_of_mem_source_typeModelChart h0 h1 g c hm A hcov hs hx
  let D := (A i.1.1).D
  let D' := (permutedChart σ (A i.1.1)).D
  let i' : OrientedIndex h0 h1 g c hm Aσ := ⟨R.idx i.1, i.2.1, isComplex_permuted σ _ i.2.2⟩
  have hx' : (SEP.Hom.ϕ R.Ψ).obj (typeModelObj h0 h1 g c hm A hcov hs i.1 q) ∈ (𝔠' i'.1).φ.source := by
    rw [R.obj]; exact mem_source_typeModelChart h0 h1 g c hm Aσ hcov' hs' i'.1 _
  have hxs' := (sbe R.isEquivalence).smooth_obj hxs
  have e : (𝔠 i.1).φ (typeModelObj h0 h1 g c hm A hcov hs i.1 q) = q.down.1 := typeModelChart_apply h0 h1 g c hm A hcov hs i.1 q
  have a3' : ∀ q : (A i.1.1).V.Space, (𝔠' i'.1).φ ((SEP.Hom.ϕ R.Ψ).obj (typeModelObj h0 h1 g c hm A hcov hs i.1 q)) =
      (show D.ParSp 0 from q.down.1) := fun q => by
    rw [R.obj]; exact typeModelChart_apply h0 h1 g c hm Aσ hcov' hs' i'.1 _
  have hS' : (𝔠' i'.1).φ ((SEP.Hom.ϕ R.Ψ).obj (typeModelObj h0 h1 g c hm A hcov hs i.1 q)) ∈ typeOrientedSet h0 h1 g c hm Aσ i'.1 hJ := by
    rw [a3' q]; rw [e] at hS
    exact ⟨(permutedPoint σ (A i.1.1) q).down.2, hS.2⟩
  have c1 := typeOrientation_isComplexAt h0 h1 g c hm A hcov hs hJ hTD hA hest i _ hx hxs hS
  have c2 := typeOrientation_isComplexAt h0 h1 g c hm Aσ hcov' hs' hJ hTD hA' hest' i' _ hx' hxs' hS'
  have n1 : IsEmpty (A i.1.1).α.dom.nodes := i.2.1
  have n2 : IsEmpty (permutedChart σ (A i'.1.1)).α.dom.nodes := i'.2.1
  let F₁ := typeComplexField h0 h1 g c hm A hcov hs i.1 hJ (O₁).hF.2.isScSmooth
  let F₂ := typeComplexField h0 h1 g c hm Aσ hcov' hs' i'.1 hJ (O₂).hF.2.isScSmooth
  let z : D.ParSp 1 := p1okZ (𝔠 i.1) hx hxs
  let z' : D'.ParSp 1 := p1okZ (𝔠' i'.1) hx' hxs'
  have ez : z = (show D.ParSp 1 from z') := D.ParSp.toBase_injective 1
    ((p1okZ_spec _ hx hxs).trans ((e.trans (a3' q).symm).trans (p1okZ_spec _ hx' hxs').symm))
  have m1 : D.ParSp.toBase 1 z ∈ D.ParSp.smooth := by
    have h := (MPolyfold.mem_smoothSet_iff (𝔠 i.1).isChart hx).1 hxs
    rw [← p1okZ_spec _ hx hxs] at h
    exact h
  have m2 : D'.ParSp.toBase 1 z' ∈ D'.ParSp.smooth := by
    have h := (MPolyfold.mem_smoothSet_iff (𝔠' i'.1).isChart hx').1 hxs'
    rw [← p1okZ_spec _ hx' hxs'] at h
    exact h
  have j1 : ∀ v ∈ D.ParSp.smooth, F₁.J z v ∈ D.ParSp.smooth := fun v hv =>
    typeComplexField_smooth h0 h1 g c hm A hcov hs i.1 hJ _ (ComplexField.z_mem hx hxs hS) m1 hv
  have j2 : ∀ v ∈ D'.ParSp.smooth, F₂.J z' v ∈ D'.ParSp.smooth := fun v hv =>
    typeComplexField_smooth h0 h1 g c hm Aσ hcov' hs' i'.1 hJ _ (ComplexField.z_mem hx' hxs' hS') m2 hv
  have a1 : IsSc1 univ (ContinuousLinearEquiv.refl ℝ (D.ParSp 0)) := ⟨_, isSc1With_id univ⟩
  have a2 : ∀ z v, scDeriv univ (ContinuousLinearEquiv.refl ℝ (D.ParSp 0)) z v = v := fun z v =>
    congrArg (fun T : D.ParSp 0 →L[ℝ] D.ParSp 0 => T v)
      (scDeriv_scOperator (ScOperator.id D.ParSp) isOpen_univ (z := z) trivial)
  have a3 : ∀ y ∈ (𝔠 i.1).φ.source, (𝔠' i'.1).φ ((SEP.Hom.ϕ R.Ψ).obj y) = (show D.ParSp 0 from (𝔠 i.1).φ y) := by
    intro y hy
    obtain ⟨q, rfl⟩ := exists_of_mem_source_typeModelChart h0 h1 g c hm A hcov hs hy
    exact (a3' q).trans (typeModelChart_apply h0 h1 g c hm A hcov hs i.1 q).symm
  have a5 : ∀ v : D.ParSp 0, (show D.ParSp 0 from F₁.J z v) = F₂.J z' v := fun v =>
    (congrArg (fun w => D.tangentJ hJ (D.ParSp.toBase 1 w) v) ez).trans (tangentJ_permuted σ D hJ (D.ParSp.toBase 1 z') v).symm
  exact eq_pullOr_of_isComplexAt_of_linear (sbe R.isEquivalence) (O₁).hF (O₂).hF _ (O₁).hsec (O₂).hsec hxs hxs' _ _ hx hx'
    F₁ F₂ hS hS' j1 j2 (A := ContinuousLinearEquiv.refl ℝ (D.ParSp 0)) a1 a2 a3 (G := permutedFormsEquiv σ D)
    (R.fibre i.1 q) (permutedForms_jForm σ D) a5 c1 c2

/-- **The oriented data for the families `A_i` and `A_i^σ` are equivalent** (Theorem 1.12, the symmetry in the marked points): the
functor is a strong bundle equivalence under which the sections `∂̄_J` and their orientations correspond. -/
def renumberingEquivalence : OrientedEquivalence O₁ O₂ where
  Ψ := R.Ψ
  isEquivalence := R.isEquivalence
  comm := R.comm
  R := typeSmoothPart h0 h1 g c hm A hcov hs
  T := {x | ∃ i : OrientedIndex h0 h1 g c hm A, x ∈ (𝔠 i.1).φ.source ∧ (𝔠 i.1).φ x ∈ typeOrientedSet h0 h1 g c hm A i.1 hJ}
  thin := isThin_typeSmoothPart h0 h1 g c hm A hcov hs
  meets x hx hxs := by
    obtain ⟨i, h2, h3, z, τ, h4, h5, h6, h7⟩ := exists_mor_of_coversSmoothPart h0 h1 g c hm A hcov hs hJ hA hx hxs
    exact ⟨τ, ⟨⟨i, h2, h3⟩, h4 ▸ h6, h4 ▸ h7⟩, h5⟩
  orientation x hx hxs := let ⟨i, h2, h3⟩ := hx
    typeOrientation_eq_pullOr_renumbering R hJ hTD hA hA' hest hest' i h2 h3 hxs

end Orientation

end GWMemoir.General
