import GWMemoir.G2C6
import GWMemoir.G1YD8
import GWMemoir.P1Hm7
import GWMemoir.P1FinalBd

/-!
# Boundary, bump functions and evaluation for a family of uniformizers with finite groups

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), read
through the 2021 book, Definitions 2.4.1, 16.1.5 (1), 16.1.8, 16.1.17, 17.1.30, Proposition 5.5.8
and Theorem 5.5.7 (pp. 195–196).

`P1ChartGood P`: every point of the M-polyfold `P` has degeneracy index `0` and lies in a chart
whose model has a level-`0` norm dominated by a Hilbert norm.

* **`g2e_chartGood_of_cover`**: it passes from `X` to `X'` along a surjective local
  sc-diffeomorphism `X → X'`, for instance to the quotient by a discrete group of translations
  (`g2e_chartGood_quot`); `g2e_chartGood_slice`: to a slice of a uniformizer.
* **`g2e_boundary`**, **`g2e_bump`**: over any polyfold construction `S` whose uniformizers have
  `P1ChartGood`, the polyfold of every strong bundle has empty boundary and sc-smooth bump
  functions.
* **`g2e_ev`**: a map `f` on the objects which is constant on isomorphism classes and sc-smooth on
  every uniformizer gives an sc-smooth map of polyfolds `ScMap`; its value at the class of `α` is
  `f(α)`.
* `g2eFam_unif`, **`g2eFam_boundary`**, **`g2eFam_bump`**, **`g2eFam_ev`**: the same for the bundle
  of a family with `G2cData`, from the conditions on the charts `Φ_i` of the family.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
  Polyfold.SBLocalization
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. Good charts -/

section Good

universe u v

/-- **`P1ChartGood` passes to the base of a surjective local sc-diffeomorphism.** -/
theorem g2e_chartGood_of_cover {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {X' : Type v} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {P : MPolyfold X}
    {P' : MPolyfold X'} {p : X → X'} (hp : P.IsLocalScDiffeo P' p) (hs : Surjective p)
    (h : P1ChartGood P) : P1ChartGood P' := by
  intro x'
  obtain ⟨x, rfl⟩ := hs x'
  obtain ⟨h0, φ, hφ, hx, hq⟩ := h x
  obtain ⟨U, U', g, hxU, hd⟩ := hp x
  refine ⟨(hp.degIndex_eq x).trans h0, _,
    MPolyfold.transportChart_isChart hd.symm hφ, ?_, hq⟩
  rw [MPolyfold.transportChart_source]
  refine ⟨hd.mapsTo hxU, ?_⟩
  rw [mem_preimage, hd.left_inv x hxU]
  exact hx

/-- **`P1ChartGood` for the quotient of a retract by a discrete group of smooth translations**. -/
theorem g2e_chartGood_quot {W : ScBanach} {C O : Set (W 0)} (Λ : G1ydLat W O)
    (hO : IsScRetract W C O) (hC : C = univ) (hW : QuadDominated (W 0)) (o₀ : O) :
    P1ChartGood (g1ydPoly Λ hO o₀) :=
  g2e_chartGood_of_cover (g1ydP_isLocalScDiffeo Λ hO o₀) (g1ydP_surjective Λ)
    (p1_chartGood_retract hO hC hW o₀)

/-- **`P1ChartGood` for a slice of a uniformizer.** -/
theorem g2e_chartGood_slice {C : GroupoidalCategory.{u}} {Ψ : C.Uniformizer} (s : G1ycSl Ψ)
    (h : P1ChartGood Ψ.P) : P1ChartGood s.unif.P :=
  p1hm_chartGood s.isOpen h

end Good

/-! ## 2. Boundary and bump functions over a polyfold construction -/

section Glob

variable {C : GCT.{1}} {S : C.PolyfoldConstruction} (hZ : S.IsZhou) (hE : S.IsEffective)
  {V : C.VectorBundle} (Fb : V.StrongBundleUniformizerConstruction S) (h339 : Proposition_3_39 Fb)

/-- **The degeneracy functor vanishes** when every uniformizer has degeneracy index `0`. -/
theorem g2e_degIndex (hU : ∀ Ψ : S.Unif, P1ChartGood Ψ.1.P) (α : C.Obj) : S.degIndex α = 0 := by
  by_cases h : ∃ (Ψ : S.Unif) (q : Ψ.1.O), C.toGroupoidStr.Isomorphic (Ψ.1.obj q) α
  · obtain ⟨Φ, q, hq⟩ := h
    rw [GCT.PolyfoldConstruction.degIndex_eq Φ hq]
    exact (hU Φ q).1
  · unfold GCT.PolyfoldConstruction.degIndex
    exact dif_neg h

/-- **`∂Z = ∅`** for every strong bundle over `Z`, if all uniformizers have `P1ChartGood`. -/
theorem g2e_boundary (hU : ∀ Ψ : S.Unif, P1ChartGood Ψ.1.P)
    (c : (ofProposition_3_39 Fb h339).BundleCoveringFamily) :
    (g2cBundle hZ hE Fb h339 c).polyfold.boundary = ∅ := by
  rw [polyfold_bundleOf]
  refine eq_empty_of_forall_notMem fun z hz => ?_
  induction z using Quotient.inductionOn with | h α => ?_
  change 1 ≤ PolyfoldClass.degIndex _ _ at hz
  erw [GCT.PolyfoldConstruction.degIndex_polyfoldClass] at hz
  rw [g2e_degIndex hU α] at hz
  omega

/-- **`Z` admits sc-smooth bump functions**, if all uniformizers have `P1ChartGood`. -/
theorem g2e_bump (hU : ∀ Ψ : S.Unif, P1ChartGood Ψ.1.P)
    (c : (ofProposition_3_39 Fb h339).BundleCoveringFamily) :
    (g2cBundle hZ hE Fb h339 c).polyfold.AdmitsBumpFunctions := by
  rw [polyfold_bundleOf]
  refine ⟨_, GCT.PolyfoldConstruction.polyfoldClass_eq _ hZ c.base, ?_⟩
  refine MPolyfold.admitsBumpFunctions_of_quadDominated fun x => ?_
  obtain ⟨k, z⟩ := x
  obtain ⟨-, φ, hφ, hz, hq⟩ := hU (c.base.Ψ k) z
  exact ⟨MPolyfold.sigmaChart k φ, MPolyfold.isChart_sigmaChart_iff.2 hφ, ⟨z, hz, rfl⟩, hq⟩

/-! ## 3. Sc-smooth maps on `Z` -/

variable {X : Type 1} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (P : MPolyfold X)
  (f : C.Obj → X) (hf : ∀ φ : C.Mor, f (C.toGroupoidStr.src φ) = f (C.toGroupoidStr.tgt φ))

/-- The map `|α| ↦ f(α)` on the orbit space. -/
def g2eOrb : C.toGroupoidStr.OrbitSpace → X :=
  Quotient.lift f (by rintro _ _ ⟨φ, rfl, rfl⟩; exact hf φ)

@[simp] theorem g2eOrb_π (α : C.Obj) : g2eOrb f hf (C.toGroupoidStr.π α) = f α := rfl

/-- The representative `(X_Ψ, |Γ_Ψ|)` of the polyfold of `g2cBundle`. -/
abbrev g2eRep (c : (ofProposition_3_39 Fb h339).BundleCoveringFamily) :
    PolyfoldStructure C.toGroupoidStr.OrbitSpace :=
  S.modelPolyfoldStructure c.base (hZ.model c.base)

theorem g2eRep_mem (c : (ofProposition_3_39 Fb h339).BundleCoveringFamily) :
    (⟦g2eRep hZ Fb h339 c⟧ : PolyfoldClass C.toGroupoidStr.OrbitSpace) =
      (g2cBundle hZ hE Fb h339 c).polyfold :=
  (S.polyfoldClass_eq hZ c.base).trans (polyfold_bundleOf _ _ _ c).symm

/-- **An sc-smooth map `Z → X` of polyfolds** from a map `f` of the objects which is constant on
isomorphism classes and sc-smooth on every uniformizer: the class of `(f, [Φ])` with
`Φ(q_λ) = f(Ψ_λ(q_λ))`. -/
def g2e_ev (hsm : ∀ Ψ : S.Unif, Ψ.1.P.IsScSmoothMap P fun q => f (Ψ.1.obj q))
    (c : (ofProposition_3_39 Fb h339).BundleCoveringFamily) :
    ScMap (g2cBundle hZ hE Fb h339 c).polyfold (⟦trivialStructure P⟧ : PolyfoldClass X) :=
  toTrivialScMap (g2eRep hZ Fb h339 c) P (f := fun x => f (S.modelObjMap c.base.Ψ x))
    ((MPolyfold.isScSmoothMap_sigma_iff _).2 fun _ => hsm _)
    (fun φ => (congrArg f ((S.modelFunctor c.base.Ψ).src_mor φ).symm).trans
      ((hf _).trans (congrArg f ((S.modelFunctor c.base.Ψ).tgt_mor φ))))
    (F := g2eOrb f hf) (fun _ => rfl) (g2eRep_mem hZ hE Fb h339 c)

/-- **The continuous map of `g2e_ev`** is `|α| ↦ f(α)`. -/
theorem g2e_ev_toFun (hsm : ∀ Ψ : S.Unif, Ψ.1.P.IsScSmoothMap P fun q => f (Ψ.1.obj q))
    (c : (ofProposition_3_39 Fb h339).BundleCoveringFamily) :
    (g2e_ev hZ hE Fb h339 P f hf hsm c).toFun = g2eOrb f hf := rfl

end Glob

/-! ## 4. A family with `G2cData` -/

section Fam

variable {C : GroupoidalCategory.{1}} {κ : Type} [Countable κ] {Φ : κ → C.Uniformizer}
  {Λ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ] [T2Space Λ]
  {I : G1ycInv Φ Λ}

/-- **A property of the M-polyfold and the functor of a uniformizer** holds for all uniformizers of
the polyfold construction `g2cS` if it holds for the `Φ_i`. -/
theorem g2eFam_unif (H : G1ycData Φ I) (p : C.Uniformizer → Prop) (h : ∀ i, p (Φ i))
    (Ψ : (g2cS H).Unif) : p Ψ.1.toUniformizer := by
  obtain ⟨⟨Ψ, hΨ⟩, α, i, hi, -⟩ := Ψ
  have e : Ψ = Φ i := hi
  subst e
  exact h i

variable [∀ i, Nonempty (Φ i).O] {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)] {D : ∀ i, GwIsoBunData (Φ i) (F i)}
  {T : G2cCocycle D} (hH : G2cData I T)

/-- **The strong polyfold bundle of the family.** -/
abbrev g2eBun : StrongPolyfoldBundle (g2cBdl hH).proj.orbitMap :=
  g2cBundle (g2cS_isZhou hH.base) (g2cS_isEffective hH.base) (g2cBdlF hH) (g2c_339 hH) (g2cBdlC hH)

/-- **`∂Z = ∅`** if the charts have `P1ChartGood`. -/
theorem g2eFam_boundary (h : ∀ i, P1ChartGood (Φ i).P) : (g2eBun hH).polyfold.boundary = ∅ :=
  g2e_boundary _ _ _ _ (g2eFam_unif hH.base (fun Ψ => P1ChartGood Ψ.P) h) _

/-- **Sc-smooth bump functions on `Z`** if the charts have `P1ChartGood`. -/
theorem g2eFam_bump (h : ∀ i, P1ChartGood (Φ i).P) :
    (g2eBun hH).polyfold.AdmitsBumpFunctions :=
  g2e_bump _ _ _ _ (g2eFam_unif hH.base (fun Ψ => P1ChartGood Ψ.P) h) _

variable {X : Type 1} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (P : MPolyfold X)
  (f : C.Obj → X) (hf : ∀ φ : C.Mor, f (C.toGroupoidStr.src φ) = f (C.toGroupoidStr.tgt φ))
  (hsm : ∀ i, (Φ i).P.IsScSmoothMap P fun q => f ((Φ i).obj q))

/-- **The sc-smooth map `Z → X`** of a map `f` of the objects which is sc-smooth on the charts. -/
def g2eFam_ev : ScMap (g2eBun hH).polyfold (⟦trivialStructure P⟧ : PolyfoldClass X) :=
  g2e_ev _ _ _ _ P f hf
    (g2eFam_unif hH.base (fun Ψ => Ψ.P.IsScSmoothMap P fun q => f (Ψ.obj q)) hsm) _

/-- The value at the class of `α` is `f(α)`. -/
theorem g2eFam_ev_π (α : C.Obj) :
    (g2eFam_ev hH P f hf hsm).toFun (C.toGroupoidStr.π α) = f α := rfl

end Fam

end GWMemoir
