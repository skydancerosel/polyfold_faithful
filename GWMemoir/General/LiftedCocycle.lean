import GWMemoir.General.LiftedTransition

/-!
# The cocycle of the lifted families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, pp. 91–98; J. Fish,
H. Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §17.7.

* `morIso`: the isomorphism of stable maps of a morphism of the category.
* `LiftedChart`: a good uniformizing family `q ↦ α_q`, `q ∈ O`, with sections so short that the maps
  `Γ` of (3.9) are invertible; its uniformizer and the strong bundle `K̂ → O`.
* **`LiftedChart.trans`**: for a morphism `Φ : α_q → α'_{q'}` the map `ξ ↦ ξ'` of the fibres with
  `Ξ'(q', ξ') ∘ TΦ = Ξ(q, ξ)`.
* **`liftedCocycle`**: these maps satisfy the cocycle condition, and for the morphisms
  `α_q → α_{g ∗ q}` they are the action of `g`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ}

/-! ## 1. The isomorphism of a morphism -/

section Mor

variable {φ ψ : (stableMaps om m δ).Mor} {x y z : (stableMaps om m δ).Obj}

/-- **The isomorphism of stable maps of a morphism.** -/
def morIso (φ : (stableMaps om m δ).Mor) {x y : (stableMaps om m δ).Obj}
    (hs : (stableMaps om m δ).toGroupoidStr.src φ = x)
    (ht : (stableMaps om m δ).toGroupoidStr.tgt φ = y) : StableMap.Iso x.1 y.1 := by
  subst hs; subst ht; exact φ.1.2.2

lemma morIso_namedMor {α α' : StableMap om m 3 (δ 0)} (f : StableMap.Iso α α')
    (n n' : StableMapName om m δ) :
    morIso (namedMor le_rfl f n n') (x := (α, n)) (y := (α', n')) rfl rfl = f := rfl

lemma morIso_comp (hs : (stableMaps om m δ).toGroupoidStr.src ψ = x)
    (ht : (stableMaps om m δ).toGroupoidStr.tgt ψ = y)
    (hs' : (stableMaps om m δ).toGroupoidStr.src φ = y)
    (ht' : (stableMaps om m δ).toGroupoidStr.tgt φ = z)
    (hs'' : (stableMaps om m δ).toGroupoidStr.src ((stableMaps om m δ).toGroupoidStr.comp φ ψ) = x)
    (ht'' : (stableMaps om m δ).toGroupoidStr.tgt ((stableMaps om m δ).toGroupoidStr.comp φ ψ) = z) :
    morIso ((stableMaps om m δ).toGroupoidStr.comp φ ψ) hs'' ht'' =
      (morIso ψ hs ht).trans (morIso φ hs' ht') := by
  obtain ⟨⟨γ, γ', f⟩, n, n'⟩ := ψ
  obtain ⟨⟨γ₁, γ₂, g⟩, n₁, n₂⟩ := φ
  subst hs; subst ht; subst ht'
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hs'
  have key : ∀ (χ : GWMor om m 3 (δ 0)) (_ : χ = ⟨γ, γ₂, f.trans g⟩)
      (h1 : (stableMaps om m δ).toGroupoidStr.src (χ, n, n₂) = (γ, n))
      (h2 : (stableMaps om m δ).toGroupoidStr.tgt (χ, n, n₂) = (γ₂, n₂)),
      morIso (χ, n, n₂) h1 h2 = f.trans g := by
    rintro _ rfl h1 h2; rfl
  exact key _ (GWMor.comp_mk g f) hs'' ht''

end Mor

/-! ## 2. The charts -/

open GoodData GoodData.UniformizingDomain

variable (om m δ) in
/-- **A good uniformizing family with its lifted family** (§3.6): good data `D` centred at `α`, whose
sections are so short that the maps `Γ` are invertible along them, the choices in the gluing, and the
set `O` of parameters. -/
structure LiftedChart (J : AlmostComplexStructure E Q) where
  α : StableMap om m 3 (δ 0)
  D : GoodData α
  short : D.IsShort J
  within : D.IsWithinExpRadius
  o : NodeOrder α.dom
  β : ℝ → ℝ
  hβ : IsCutoff β
  hT : SmallDiskStructure.TorusConstituents α.dom
  V : D.UniformizingDomain o hβ hT

namespace LiftedChart

variable {J : AlmostComplexStructure E Q} (A A' A'' : LiftedChart om m δ J)

/-- The uniformizer `G ⋉ O → C`. -/
abbrev unif : (stableMaps om m δ).Uniformizer := uniformizer A.V

/-- The space `F` of the `(0,1)`-forms along `u`, in the universe of the category. -/
abbrev F : Type 1 := ULift.{1} (A.D.Fu J 0)

/-- **The strong bundle `K̂ → O`** with the action of `G`. -/
abbrev data : GwIsoBunData A.unif A.F := A.V.bundleData J

/-- It is a member of the uniformizer construction of the good uniformizing families. -/
theorem unif_mem (q : A.V.Space) :
    A.unif ∈ (goodUniformizers om m δ).F (A.unif.obj q) :=
  ⟨⟨q, rfl⟩, A.α, A.D, A.within, A.o, A.β, A.hβ, A.hT, A.V, rfl⟩

/-- The fibre `L(q)` and the fibre of `K̂` over `q`. -/
def fibreEquiv (q : A.V.Space) : A.data.rep.L q ≃L[ℝ] hatFibre J (par q) 0 :=
  ContinuousLinearEquiv.equivOfInverse
    (((ContinuousLinearEquiv.ulift (R₁ := ℝ) (M₁ := A.D.Fu J 0) : A.F →L[ℝ] A.D.Fu J 0).comp
      (A.data.rep.L q).subtypeL).codRestrict (hatFibre J (par q) 0) fun w =>
        (mem_bundleData_L q w.1).1 w.2)
    (((ContinuousLinearEquiv.ulift (R₁ := ℝ) (M₁ := A.D.Fu J 0)).symm : A.D.Fu J 0 →L[ℝ] A.F).comp
      (hatFibre J (par q) 0).subtypeL |>.codRestrict (A.data.rep.L q) fun w =>
        (mem_bundleData_L q _).2 w.2)
    (fun _ => rfl) fun _ => rfl

variable {A A' A''}

lemma fibreEquiv_val (q : A.V.Space) (w : A.data.rep.L q) : (A.fibreEquiv q w).1 = w.1.down := rfl

/-- The isomorphism `Φ : α_q → α'_{q'}` of a transition `(q, Φ, q')`. -/
def transIso (h : A.unif.Trans A'.unif) :
    StableMap.Iso (fam A.hT (par (show A.V.Space from h.src)))
      (fam A'.hT (par (show A'.V.Space from h.tgt))) :=
  morIso h.mor h.src_mor h.tgt_mor

/-- **The map of a transition on the fibres** (p. 95): `ξ ↦ ξ'`, `Ξ'(q', ξ') ∘ TΦ = Ξ(q, ξ)`. -/
def trans (h : A.unif.Trans A'.unif) : A.data.rep.L h.src →L[ℝ] A'.data.rep.L h.tgt :=
  ((A'.fibreEquiv h.tgt).symm : hatFibre J (par (show A'.V.Space from h.tgt)) 0 →L[ℝ]
    A'.data.rep.L h.tgt).comp
    ((GoodData.fibreMap A.hT A'.hT A.short A'.short (transIso h) :
      hatFibre J (par (show A.V.Space from h.src)) 0 →L[ℝ]
        hatFibre J (par (show A'.V.Space from h.tgt)) 0).comp
      (A.fibreEquiv h.src : A.data.rep.L h.src →L[ℝ]
        hatFibre J (par (show A.V.Space from h.src)) 0))

theorem trans_val (h : A.unif.Trans A'.unif) (w : A.data.rep.L h.src) :
    (trans h w).1.down =
      (GoodData.fibreMap A.hT A'.hT A.short A'.short (transIso h) (A.fibreEquiv h.src w)).1 := rfl

end LiftedChart

open LiftedChart

/-! ## 3. The cocycle -/

/-- **The cocycle of the lifted families**: the transitions on the fibres satisfy
`(Φ' ∘ Φ)_* = Φ'_* ∘ Φ_*`, and the morphisms `α_q → α_{g ∗ q}` act by `ξ ↦ ξ ∘ Tg⁻¹`. -/
def liftedCocycle {J : AlmostComplexStructure E Q} {κ : Type*} (A : κ → LiftedChart om m δ J) :
    G2cCocycle (Φ := fun i => (A i).unif) fun i => (A i).data where
  T i j h := trans h
  T_comp i j k a b h v w hw := by
    obtain ⟨q₁, φ, q₂, hs, ht⟩ := b
    obtain ⟨q₃, ψ, q₄, hs', ht'⟩ := a
    change q₃ = q₂ at h
    subst h
    have hw' : w = trans (A := A i) (A' := A j) ⟨q₁, φ, q₃, hs, ht⟩ v := Subtype.ext hw
    subst hw'
    refine ULift.ext _ _ ?_
    have e : transIso (A := A i) (A' := A k) (GroupoidStr.TransitionSet.comp
        (⟨q₃, ψ, q₄, hs', ht'⟩ : (A j).unif.Trans (A k).unif) ⟨q₁, φ, q₃, hs, ht⟩
          (GroupoidStr.TransitionSet.mor_composable_of_src_eq_tgt rfl)) =
        (transIso (A := A i) (A' := A j) ⟨q₁, φ, q₃, hs, ht⟩).trans
          (transIso (A := A j) (A' := A k) ⟨q₃, ψ, q₄, hs', ht'⟩) := morIso_comp _ _ _ _ _ _
    refine (congrArg (fun Φ => (GoodData.fibreMap (A i).hT (A k).hT (A i).short (A k).short Φ
      ((A i).fibreEquiv q₁ v)).1) e).trans ?_
    exact congrArg Subtype.val (GoodData.fibreMap_trans (A i).hT (A j).hT (A k).hT (A i).short (A j).short
      (A k).short (transIso (A := A i) (A' := A j) ⟨q₁, φ, q₃, hs, ht⟩)
        (transIso (A := A j) (A' := A k) ⟨q₃, ψ, q₄, hs', ht'⟩) ((A i).fibreEquiv q₁ v))
  T_hat i g q v := by
    refine ULift.ext _ _ ?_
    exact GoodData.fibreMap_famIso (A i).hT (A i).short (show (A i).V.Grp from g).down
      (q := par (show (A i).V.Space from q)) rfl ((A i).fibreEquiv q v)

end GWMemoir.General
