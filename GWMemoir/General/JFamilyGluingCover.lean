import GWMemoir.General.JFamilyGluing
import GWMemoir.General.JFamilyCoverModels
import GWMemoir.G2C6
import Polyfold.Chapter19.StrongBundleTransport

/-!
# Sc-Fredholm sections in families, III: the models of the bundle `W`

Memoir, §3.6, Theorems 1.10, 1.12; 2021 Corollary 15.3.10.  The bundle `W → Z` of a family `(Ψ_i)` of uniformizers with
bundle data `K_i → O_i` and a cocycle `T` has the model `W_Ψ → X_Ψ` over the disjoint union of the `O_i`.  Sections of the
pieces which are carried to each other by the cocycle define a section functor of the model.

## Main results

* `coverSection v`: the section `(i, q) ↦ (i, v_i(q))` of the model; `isFunctorialSection_coverSection`: it is functorial if
  `T_a(v_i(s(a))) = v_j(t(a))`; `g2cDbar_eq_coverSection`: the Cauchy–Riemann section is of this form.
* **`coverHomotopy`**: a family `v_t` of such sections which is constant near the ends of `[0, 1]`, and which over every piece is
  a tame sc-Fredholm section over `ℝ × O_i`, is an arc of sc-Fredholm sections.
* `coverChangeMap`: isomorphisms `Θ_i` of the bundles over the pieces for two systems of bundle data over the same uniformizers,
  compatible with the cocycles, define a functor of the models over the identity; **`equivalences_coverChangeMap`**: it is a
  strong bundle equivalence; `isScFredholmSectionTame_coverSection_change`: transport of the tame sc-Fredholm property.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir.General

open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongBundle
  Polyfold.GroupoidalCategory.BanachFunctor Polyfold.EpStrongBundle Polyfold.SEP
open Polyfold.GCT.VectorBundle.StrongPolyfoldBundleConstruction Polyfold.GCT.PolyfoldConstruction

section Cover

variable {C : GCT.{1}} {κ : Type} {Ψ : κ → C.LocalUniformizer}
  (hcov : G1ycCov fun i => (Ψ i).toUniformizer)
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)}
  (T : G2cCocycle (Φ := fun i => (Ψ i).toUniformizer) D)
  (S : C.PolyfoldConstruction) (hmemS : ∀ i, ∃ α, Ψ i ∈ S.F α)
  (hB : G2cTrans T S hmemS)

local notation "WW" => coverModel hcov T S hmemS hB

/-! ### Sections of the model -/

/-- **The section `(i, q) ↦ (i, v_i(q))`** of the model `W_Ψ → X_Ψ`. -/
def coverSection (v : ∀ i q, (D i).rep.L q) : (WW).Obj → (WW).W :=
  sigmaSection (X := fun i : ULift.{1} κ => (Ψ i.down).O) (Y := fun i : ULift.{1} κ => (D i.down).K)
    fun i q => (D i.down).lift q (v i.down q)

theorem isSection_coverSection (v : ∀ i q, (D i).rep.L q) : IsSection (WW).P (coverSection hcov T S hmemS hB v) :=
  isSection_sigmaSection (p := fun i : ULift.{1} κ => (D i.down).p) fun i q => (D i.down).p_lift q _

/-- **The action of a morphism `a : (i, q) → (j, q')` on the model** is `k ↦ T_a(k)`. -/
theorem coverModel_μ (i j : κ) (a : S.Tr ⟨Ψ i, hmemS i⟩ ⟨Ψ j, hmemS j⟩) (w : (D i).K) (h : (D i).p w = a.src)
    (h' : (WW).P (⟨ULift.up i, w⟩ : Σ i : ULift.{1} κ, (D i.down).K) = (WW).X.src ⟨(ULift.up i, ULift.up j), a⟩) :
    (WW).E.μ ⟨(⟨(ULift.up i, ULift.up j), a⟩, (⟨ULift.up i, w⟩ : Σ i : ULift.{1} κ, (D i.down).K)), h'⟩ =
      (⟨ULift.up j, (D j).lift a.tgt (T.T i j a ((D i).fiber _ ⟨w, h⟩))⟩ : Σ i : ULift.{1} κ, (D i.down).K) :=
  congrArg (Sigma.mk (β := fun i : ULift.{1} κ => (D i.down).K) (ULift.up j))
    (congrFun (g2c_transT_eq hcov T S hmemS hB i j (g2cΨb hcov T S hmemS hB i).2 (g2cΨb hcov T S hmemS hB j).2) ⟨(a, w), h⟩)

/-- **The section is functorial** if the cocycle carries the `v_i` to each other. -/
theorem isFunctorialSection_coverSection {v : ∀ i q, (D i).rep.L q}
    (hv : ∀ i j (a : (Ψ i).toUniformizer.Trans (Ψ j).toUniformizer), T.T i j a (v i a.src) = v j a.tgt) :
    (WW).E.IsFunctorialSection (isSection_coverSection hcov T S hmemS hB v) := by
  rintro ⟨⟨⟨i⟩, ⟨j⟩⟩, a⟩
  refine Eq.trans ?_ (coverModel_μ hcov T S hmemS hB i j a _ ((D i).p_lift _ (v i a.src)) _).symm
  have e : (D i).fiber a.src ⟨(D i).lift a.src (v i a.src), (D i).p_lift _ _⟩ = v i a.src := gwIsoBun_fiber_lift (D i) _ _
  refine congrArg (Sigma.mk (β := fun i : ULift.{1} κ => (D i.down).K) (ULift.up j)) (congrArg ((D j).lift a.tgt) ?_)
  exact (hv i j a).symm.trans (congrArg (T.T i j a) e.symm)

/-- The section vanishes at `(i, q)` if and only if `v_i(q) = 0`. -/
theorem mem_solutionSet_coverSection (v : ∀ i q, (D i).rep.L q) (i : ULift.{1} κ) (q : (Ψ i.down).O) :
    (⟨i, q⟩ : Σ i : ULift.{1} κ, (Ψ i.down).O) ∈ solutionSet (WW).P (coverSection hcov T S hmemS hB v) ↔ v i.down q = 0 := by
  have h1 : (⟨i, fiberZero (D i.down).p q⟩ : Σ i : ULift.{1} κ, (D i.down).K) =
      fiberZero (sigmaBundleProj fun i : ULift.{1} κ => (D i.down).p) ⟨i, q⟩ :=
    (isStrongBundleMap_sigmaMk (fun i : ULift.{1} κ => (D i.down).B) i).map_fiberZero q
  have h2 : fiberZero (D i.down).p q = (D i.down).lift q 0 :=
    congrArg Subtype.val ((D i.down).fiber q).symm.map_zero.symm
  constructor
  · intro h
    have h3 : (⟨i, (D i.down).lift q (v i.down q)⟩ : Σ i : ULift.{1} κ, (D i.down).K) = ⟨i, (D i.down).lift q 0⟩ :=
      h.trans (h1.symm.trans (congrArg (Sigma.mk i) h2))
    exact ((D i.down).fiber q).symm.injective (Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.1 h3).2))
  · intro h
    refine Eq.trans (congrArg (fun w => (⟨i, (D i.down).lift q w⟩ : Σ i : ULift.{1} κ, (D i.down).K)) h) ?_
    exact (congrArg (Sigma.mk i) h2.symm).trans h1

variable {hcov T S hmemS hB} in
/-- **Tameness is a property of the pieces.** -/
theorem isScFredholmSectionTame_coverSection {v : ∀ i q, (D i).rep.L q} :
    (WW).B.IsScFredholmSectionTame (coverSection hcov T S hmemS hB v) ↔
      ∀ i, (D i).B.IsScFredholmSectionTame fun q => (D i).lift q (v i q) :=
  (isScFredholmSectionTame_sigma_iff (B := fun i : ULift.{1} κ => (D i.down).B) _).trans
    ⟨fun h i => h (ULift.up i), fun h i => h i.down⟩

/-! ### Families of sections -/

/-- **The family of sections of the model** defined by a family `v_t`, `t ∈ ℝ`, of sections of the pieces, as one section over
`[0, 1] × X_Ψ`. -/
def coverArc (v : ℝ → ∀ i q, (D i).rep.L q) : ((WW).cubeSEP 1).Obj → ((WW).cubeSEP 1).W :=
  arcSection (fun t => coverSection hcov T S hmemS hB (v t)) fun t => isSection_coverSection hcov T S hmemS hB (v t)

/-- **The arc of sc-Fredholm sections of the model** defined by a family `v_t`, `t ∈ ℝ`, of sections of the pieces which is
equal to `f₀` for `t < 1/3` and to `f₁` for `t > 2/3`. -/
def coverHomotopy {v : ℝ → ∀ i q, (D i).rep.L q} {f₀ f₁ : (WW).Obj → (WW).W}
    (hv : ∀ t i j (a : (Ψ i).toUniformizer.Trans (Ψ j).toUniformizer), T.T i j a (v t i a.src) = v t j a.tgt)
    (h₀ : (WW).B.IsScFredholmSectionTame f₀) (h₁ : (WW).B.IsScFredholmSectionTame f₁)
    (e₀ : ∀ t < 1 / 3, coverSection hcov T S hmemS hB (v t) = f₀)
    (e₁ : ∀ t, 2 / 3 < t → coverSection hcov T S hmemS hB (v t) = f₁)
    (hloc : ∀ i, IsTameFredholmArc (D i).B (fun t q => (D i).lift q (v t i q)) fun _ q => (D i).p_lift q _)
    (hc : ((WW).cubeSEP 1).E.HasCompactSolutionSetEp (coverArc hcov T S hmemS hB v)) :
    SectionHomotopy h₀.isScSmooth.1 h₁.isScSmooth.1 :=
  arcHomotopy (f := fun t => coverSection hcov T S hmemS hB (v t)) (hf := fun t => isSection_coverSection hcov T S hmemS hB (v t))
    h₀ h₁ (fun t => isFunctorialSection_coverSection hcov T S hmemS hB (hv t)) e₀ e₁
    (fun z h0 h1 => by
      have := MPolyfold.paracompactSpace_prod (cubePolyfold 1) (WW).X.PObj
      have h2 := (WW).B.paracompactSpace_pullback ((cubePolyfold 1).prod (WW).X.PObj)
        (Prod.snd : (Fin 1 → unitInterval) × (WW).Obj → (WW).Obj)
      haveI : ParacompactSpace ((Fin 1 → unitInterval) × Σ i : ULift.{1} κ, (Ψ i.down).O) := this
      haveI : ParacompactSpace (pullbackSpace (sigmaBundleProj fun i : ULift.{1} κ => (D i.down).p)
        (Prod.snd : (Fin 1 → unitInterval) × (Σ i : ULift.{1} κ, (Ψ i.down).O) → _)) := h2
      exact isTameFredholmAt_arc_sigma (fun i : ULift.{1} κ => (D i.down).B)
        (fun t i q => (D i.down).lift q (v t i.down q)) (fun t i q => (D i.down).p_lift q _) (fun i => hloc i.down) z h0 h1) hc

/-- The section of the arc is `coverArc`. -/
theorem coverHomotopy_F {v : ℝ → ∀ i q, (D i).rep.L q} {f₀ f₁ : (WW).Obj → (WW).W} (hv) (h₀ : (WW).B.IsScFredholmSectionTame f₀)
    (h₁ : (WW).B.IsScFredholmSectionTame f₁) (e₀) (e₁) (hloc) (hc) :
    (coverHomotopy hcov T S hmemS hB (v := v) hv h₀ h₁ e₀ e₁ hloc hc).F = coverArc hcov T S hmemS hB v := rfl

end Cover

/-! ### The Cauchy–Riemann section is a section of this form -/

section Dbar

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ} {J : AlmostComplexStructure E Q}
  {C : GCT.{1}} {κ : Type} {Ψ : κ → C.LocalUniformizer} (hcov : G1ycCov fun i => (Ψ i).toUniformizer)
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)}
  (T : G2cCocycle (Φ := fun i => (Ψ i).toUniformizer) D)
  (S : C.PolyfoldConstruction) (hmemS : ∀ i, ∃ α, Ψ i ∈ S.F α) (hB : G2cTrans T S hmemS)
  {Lb : StableMapLabel om m k δ C.toGroupoidalCategory} {g : ∀ i q, (D i).rep.L q}
  (hs : G2cSec (Φ := fun i => (Ψ i).toUniformizer) Lb J T g) (k' : ℕ) (δ' : ℝ)

/-- **The representative of the Cauchy–Riemann section** is `(i, q) ↦ (i, g_i(q))`. -/
theorem g2cDbar_eq_coverSection :
    g2cDbar (g2cFb hcov T S hmemS hB) (g2c_proposition_3_39 hcov T S hmemS hB) (g2cFibRep hcov T S hmemS hB hs k' δ')
      (g2cFibRep_dbarInDom hcov T S hmemS hB hs k' δ') (g2cCover hcov T S hmemS hB) =
      coverSection hcov T S hmemS hB g := by
  refine g2cDbar_eq_pieces.trans ?_
  exact congrArg sigmaSection (funext fun i => g2cPiece_eq hcov T S hmemS hB hs k' δ' i)

end Dbar

/-! ### Two systems of bundle data over the same uniformizers -/

section Change

variable {C : GCT.{1}} {κ : Type} {Ψ : κ → C.LocalUniformizer}
  (hcov : G1ycCov fun i => (Ψ i).toUniformizer)
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)]
  {F' : κ → Type 1} [∀ i, NormedAddCommGroup (F' i)] [∀ i, NormedSpace ℝ (F' i)] [∀ i, CompleteSpace (F' i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)} {D' : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F' i)}
  (T : G2cCocycle (Φ := fun i => (Ψ i).toUniformizer) D) (T' : G2cCocycle (Φ := fun i => (Ψ i).toUniformizer) D')
  (S : C.PolyfoldConstruction) (hmemS : ∀ i, ∃ α, Ψ i ∈ S.F α)
  (hB : G2cTrans T S hmemS) (hB' : G2cTrans T' S hmemS)
  (c : ∀ i q, (D' i).rep.L q ≃L[ℝ] (D i).rep.L q)

/-- The map `Θ_i : K'_i → K_i` of the total spaces given by the isomorphisms `c_i(q)` of the fibres. -/
def pieceChange (i : κ) (w : (D' i).K) : (D i).K := (D i).lift ((D' i).p w) (c i ((D' i).p w) ((D' i).fiber _ ⟨w, rfl⟩))

lemma pieceChange_eq (i : κ) {q : (Ψ i).O} {w : (D' i).K} (h : (D' i).p w = q) :
    pieceChange c i w = (D i).lift q (c i q ((D' i).fiber q ⟨w, h⟩)) := by
  subst h; rfl

lemma pieceChange_lift (i : κ) (q : (Ψ i).O) (v : (D' i).rep.L q) :
    pieceChange c i ((D' i).lift q v) = (D i).lift q (c i q v) := by
  rw [pieceChange_eq c i ((D' i).p_lift q v), gwIsoBun_fiber_lift]

variable (hiso : ∀ i, ∃ Θ' : (D i).K → (D' i).K, (D' i).B.IsStrongBundleIso (D i).B id (pieceChange c i) id Θ')
  (hcT : ∀ i j (a : (Ψ i).toUniformizer.Trans (Ψ j).toUniformizer) (w : (D' i).rep.L a.src),
    T.T i j a (c i a.src w) = c j a.tgt (T'.T i j a w))

local notation "WW" => coverModel hcov T S hmemS hB
local notation "WW'" => coverModel hcov T' S hmemS hB'

/-- The identity functor of the base ep-groupoids. -/
def coverChangeBase : EpFunctor (WW').X (WW).X := S.modelMap (coverBase S hmemS) (coverIndex id)

/-- The map `(i, w) ↦ (i, Θ_i(w))` of the total spaces. -/
def coverChangeTotal : (WW').W → (WW).W :=
  Sigma.map (β₁ := fun i : ULift.{1} κ => (D' i.down).K) (β₂ := fun i : ULift.{1} κ => (D i.down).K)
    (coverIndex id) fun i w => pieceChange c i.down w

include hiso in
theorem isStrongBundleMap_coverChangeTotal :
    (WW').B.IsStrongBundleMap (WW).B (coverChangeBase hcov T T' S hmemS hB hB').obj
      (coverChangeTotal hcov T T' S hmemS hB hB' c) :=
  StrongBundle.isStrongBundleMap_sigmaMap (fun i : ULift.{1} κ => (D' i.down).B) (fun i : ULift.{1} κ => (D i.down).B)
    fun i => (hiso i.down).choose_spec.toMap

include hiso hcT in
theorem isMap_coverChangeTotal : (WW').E.IsMap (WW).E (coverChangeBase hcov T T' S hmemS hB hB')
    (coverChangeTotal hcov T T' S hmemS hB hB' c) where
  isStrongBundleMap := isStrongBundleMap_coverChangeTotal hcov T T' S hmemS hB hB' c hiso
  map_μ γ w h := by
    obtain ⟨⟨⟨i'⟩, ⟨j⟩⟩, a⟩ := γ
    obtain ⟨⟨i⟩, w⟩ := w
    change (⟨ULift.up i, (D' i).p w⟩ : Σ i : ULift.{1} κ, (Ψ i.down).O) = ⟨ULift.up i', a.src⟩ at h
    obtain ⟨h1, h'⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl : i = i' := congrArg ULift.down h1
    have h'' : (D' i).p w = a.src := eq_of_heq h'
    have h3 : (D i).p (pieceChange c i w) = a.src := ((D i).p_lift _ _).trans h''
    refine (congrArg (coverChangeTotal hcov T T' S hmemS hB hB' c) (coverModel_μ hcov T' S hmemS hB' i j a w h'' _)).trans
      (Eq.trans ?_ (coverModel_μ hcov T S hmemS hB i j a (pieceChange c i w) h3 _).symm)
    refine congrArg (Sigma.mk (β := fun i : ULift.{1} κ => (D i.down).K) (ULift.up j)) ?_
    refine (pieceChange_lift c j a.tgt _).trans (congrArg ((D j).lift a.tgt) ?_)
    refine (hcT i j a _).symm.trans (congrArg (T.T i j a) ?_)
    refine Eq.trans (gwIsoBun_fiber_lift (D i) _ _).symm (congrArg ((D i).fiber a.src) (Subtype.ext ?_))
    exact (pieceChange_eq c i h'').symm

/-- **The functor of the models defined by the isomorphisms `Θ_i`.** -/
def coverChangeMap : (WW') ⟶ (WW) :=
  ⟨coverChangeBase hcov T T' S hmemS hB hB', (isMap_coverChangeTotal hcov T T' S hmemS hB hB' c hiso hcT).liftFunctor,
    (isMap_coverChangeTotal hcov T T' S hmemS hB hB' c hiso hcT).isStrongBundleFunctor_liftFunctor⟩

/-- **It is a strong bundle equivalence.** -/
theorem equivalences_coverChangeMap : SEP.equivalences (coverChangeMap hcov T T' S hmemS hB hB' c hiso hcT) := by
  refine SEP.equivalences_of_isStrongBundleIsoOn _ (S.isEquivalence_modelMap (g2cCover hcov T' S hmemS hB').cover) ?_ ?_ ?_
  · rintro ⟨i, v⟩ ⟨i', v'⟩ hP he
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 hP
    exact congrArg (Sigma.mk i) ((Function.LeftInverse.injective (hiso i.down).choose_spec.left_inv) (eq_of_heq (Sigma.mk.inj_iff.1 he).2))
  · intro x
    exact StrongBundle.isStrongBundleIsoOn_sigmaMap (fun i : ULift.{1} κ => (D' i.down).B)
      (fun i : ULift.{1} κ => (D i.down).B) (fun i => (hiso i.down).choose_spec.toMap)
      (fun i y => ⟨univ, univ, mem_univ y, (hiso i.down).choose_spec.isStrongBundleIsoOn_univ⟩) x
  · rintro ⟨i, v⟩ hw
    refine (StrongBundle.mem_oneSet_sigma_iff (B := fun i : ULift.{1} κ => (D' i.down).B) v).2 ?_
    have h1 := (StrongBundle.mem_oneSet_sigma_iff (B := fun i : ULift.{1} κ => (D i.down).B) (i := i) (pieceChange c i.down v)).1 hw
    have h2 := (hiso i.down).choose_spec.invMap.mapsTo_oneSet h1
    exact (congrArg (· ∈ (D' i.down).B.oneSet) ((hiso i.down).choose_spec.left_inv v)).mp h2

/-- **The sections correspond**: `Θ(i, v'_i(q)) = (i, c_i(v'_i(q)))`. -/
theorem coverChangeMap_coverSection (v' : ∀ i q, (D' i).rep.L q) (x : (WW').Obj) :
    (SEP.Hom.Φ (coverChangeMap hcov T T' S hmemS hB hB' c hiso hcT)).obj (coverSection hcov T' S hmemS hB' v' x) =
      coverSection hcov T S hmemS hB (fun i q => c i q (v' i q))
        ((SEP.Hom.ϕ (coverChangeMap hcov T T' S hmemS hB hB' c hiso hcT)).obj x) :=
  congrArg (Sigma.mk (β := fun i : ULift.{1} κ => (D i.down).K) x.1) (pieceChange_lift c x.1.down x.2 _)

variable {T T' c}

include hiso in
/-- **Transport of the tame sc-Fredholm property** by the isomorphisms `Θ_i`. -/
theorem isScFredholmSectionTame_pieceChange {i : κ} {v' : ∀ q, (D' i).rep.L q}
    (h : (D' i).B.IsScFredholmSectionTame fun q => (D' i).lift q (v' q)) :
    (D i).B.IsScFredholmSectionTame fun q => (D i).lift q (c i q (v' q)) := by
  obtain ⟨Θ', hΘ⟩ := hiso i
  have e : (fun q => (D i).lift q (c i q (v' q))) = pieceChange c i ∘ fun q => (D' i).lift q (v' q) :=
    funext fun q => (pieceChange_lift c i q _).symm
  let L := hΘ.symm.isStrongBundleIsoOn_univ.toLocalIso
  have hΨ : ∀ w, L.Ψ w = pieceChange c i w := fun w => by
    have h1 := L.zero.right_inv w (mem_univ _)
    exact (hΘ.right_inv (L.Ψ w)).symm.trans (congrArg (pieceChange c i) h1)
  rw [e]
  refine isScFredholmSectionTame_of_forall ⟨fun q => ?_, hΘ.toMap.isScSmoothMap.comp h.isScSmooth.2⟩
    fun q => ⟨univ, univ, L, fun q => (D' i).lift q (v' q), mem_univ q, fun q _ => (hΨ _).symm, h⟩
  exact (hΘ.toMap.covers _).trans ((D' i).p_lift q _)

end Change

end GWMemoir.General
