import GWMemoir.General.JFamilyGluingCover
import GWMemoir.General.JFamilyCompactness
import GWMemoir.General.JFamilyBundleIso
import GWMemoir.General.IndependenceEquivalence
import GWMemoir.General.Theorem112Final

/-!
# Sc-Fredholm sections in families, IV: a path of almost complex structures

Memoir, Theorems 1.11, 1.12; 2021 Corollary 15.3.10.  Let `J_t` be a path of almost complex structures compatible with `ω`,
constant near its ends, and let `(B_i)` be good uniformizing families for the path which meet every isomorphism class of
stable maps.  The Cauchy–Riemann sections for the `J_t`, read in the bundle for `J_0`, are glued to one section functor
`F(t, (i, p)) = (t, (i, s_i(t, p)))` over `[0, 1] × X`, where `W → X` is the model of the bundle `W → Z_{g,m,A}` for `J_0`.

## Main results

* `pathSection t`: the section functor `(i, p) ↦ (i, s_i(t, p))` of the model for `J_0`; `pathSection_of_eq`: where `J_t = J_0` it
  is the Cauchy–Riemann section for `J_0`; `isFunctorialSection_pathSection`.
* `pathEquivalence`: the changes of the fibres define a functor from the model for `J_1` to the model for `J_0`;
  **`equivalences_pathEquivalence`**: it is a strong bundle equivalence; **`pathEquivalence_typeDbar`**: it carries the
  Cauchy–Riemann section for `J_1` to `s(1, ·)`.
* `tame_pathSection_one`, `isScFredholmSectionFunctor_pathSection_one`: `s(1, ·)` is a tame sc-Fredholm section functor.
* `PathSectionsFredholm B`: the sections `s_i` over `ℝ × O_i` are tame sc-Fredholm sections;
  `pathSectionsFredholm_of_chartProps`: this follows from Propositions 4.7, 4.23, 4.25 for them.
* **`pathHomotopy`**: the arc of sc-Fredholm sections from the Cauchy–Riemann section for `J_0` to `s(1, ·)`.  The hypotheses are
  the estimates of Chapter 4 for `J_0`, `J_1`, the property `PathSectionsFredholm B` and the compactness of the solution set.
* **`compact_pathArc`**: the solution set of the arc is compact, by Gromov compactness for the path.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace CategoryTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongRetr Polyfold.StrongBundle
open Polyfold.EPLocalization Polyfold.EPLocalization.EPLoc
open Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization Polyfold.StrongPolyfoldBundleStructure
open Polyfold.GCT Polyfold.GCT.VectorBundle
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GWMemoir GoodData GoodData.UniformizingDomain LiftedChart

section Sub

variable {C : GCT.{1}} {κ : Type} {A : Set C.Obj} {Φ : κ → C.LocalUniformizer} (hA : IsOpen (C.toGroupoidStr.π '' A))
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)]
  {F' : κ → Type 1} [∀ i, NormedAddCommGroup (F' i)] [∀ i, NormedSpace ℝ (F' i)] [∀ i, CompleteSpace (F' i)]
  {D : ∀ i, GwIsoBunData (Φ i).toUniformizer (F i)} {D' : ∀ i, GwIsoBunData (Φ i).toUniformizer (F' i)}
  (c : ∀ i q, (D' i).rep.L q ≃L[ℝ] (D i).rep.L q)

/-- The isomorphisms of the bundles over the uniformizers with values in a subcategory. -/
theorem exists_iso_pieceChange_sub (h : ∀ i, ∃ Θ' : (D i).K → (D' i).K,
    (D' i).B.IsStrongBundleIso (D i).B id (pieceChange c i) id Θ') (i : SubGCT.IndexOn A Φ) :
    ∃ Θ' : (SubGCT.famData D hA i).K → (SubGCT.famData D' hA i).K,
      (SubGCT.famData D' hA i).B.IsStrongBundleIso (SubGCT.famData D hA i).B id
        (pieceChange (Ψ := SubGCT.famOn hA) (D := SubGCT.famData D hA) (D' := SubGCT.famData D' hA)
          (fun i => c i.1) i) id Θ' := h i.1

/-- The sc-Fredholm property over the uniformizers with values in a subcategory. -/
theorem isTameFredholmArc_sub {v : ℝ → ∀ i q, (D i).rep.L q}
    (h : ∀ i, IsTameFredholmArc (D i).B (fun t q => (D i).lift q (v t i q)) fun _ q => (D i).p_lift q _)
    (i : SubGCT.IndexOn A Φ) : IsTameFredholmArc (SubGCT.famData D hA i).B
      (fun t q => (SubGCT.famData D hA i).lift q (v t i.1 q)) fun _ q => (SubGCT.famData D hA i).p_lift q _ := h i.1

end Sub

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {P : CayleyPath om}

/-- The lifted families for `J_t`. -/
abbrev pathCharts {κ : Type} (B : κ → PathChart m δ P) (t : ℝ) : κ → LiftedChart om m δ (P.J t) := fun i => (B i).at t

section Path

variable (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ : Type} (B : κ → PathChart m δ P)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (B i).V.Space),
    Nonempty (StableMap.Iso γ (fam (B i).hT (par x))))
  (hs : ∀ t, LiftedTransitionsSmooth TD (pathCharts B t))

/-- The model `W → X` of the bundle for `J_t`. -/
abbrev pathModel (t : ℝ) := typeModel h0 h1 g c hm (pathCharts B t) hcov (hs t)

/-! ### The sections -/

/-- **The section `(i, p) ↦ (i, s_i(t, p))`** of the model for `J_0`. -/
def pathSection (t : ℝ) : (pathModel h0 h1 g c hm B hcov hs 0).Obj → (pathModel h0 h1 g c hm B hcov hs 0).W :=
  coverSection (type_cov hm (pathCharts B 0) hcov) (typeT hm (pathCharts B 0)) (typeConstruction hm h0 h1 g c)
    (typeLU_mem hm (pathCharts B 0)) (type_trans hm (pathCharts B 0) (hs 0))
    fun i : TypeIndex h0 h1 g c hm (pathCharts B 0) => (B i.1).pathVal t

theorem isSection_pathSection (t : ℝ) :
    IsSection (pathModel h0 h1 g c hm B hcov hs 0).P (pathSection h0 h1 g c hm B hcov hs t) :=
  isSection_coverSection _ _ _ _ _ _

/-- The transitions carry the sections `s_i(t, ·)` to each other. -/
theorem pathVal_equivariant (t : ℝ) (i j : TypeIndex h0 h1 g c hm (pathCharts B 0))
    (a : (typeLU hm (pathCharts B 0) i).toUniformizer.Trans (typeLU hm (pathCharts B 0) j).toUniformizer) :
    (typeT hm (pathCharts B 0)).T i j a ((B i.1).pathVal t a.src) = (B j.1).pathVal t a.tgt :=
  PathChart.trans_pathVal t (SubGCT.trOf (isOpen_typeObj hm) a)

/-- **The sections are functorial.** -/
theorem isFunctorialSection_pathSection (t : ℝ) :
    (pathModel h0 h1 g c hm B hcov hs 0).E.IsFunctorialSection (isSection_pathSection h0 h1 g c hm B hcov hs t) :=
  isFunctorialSection_coverSection _ _ _ _ _ (pathVal_equivariant h0 h1 g c hm B t)

/-- **The Cauchy–Riemann section for `J_t`** on its own model is `(i, p) ↦ (i, f̂_i(p))`. -/
theorem typeDbar_eq_coverSection (t : ℝ) :
    typeDbar h0 h1 g c hm (pathCharts B t) hcov (hs t) =
      coverSection (type_cov hm (pathCharts B t) hcov) (typeT hm (pathCharts B t)) (typeConstruction hm h0 h1 g c)
        (typeLU_mem hm (pathCharts B t)) (type_trans hm (pathCharts B t) (hs t))
        fun i : TypeIndex h0 h1 g c hm (pathCharts B t) => ((B i.1).at t).crVal :=
  g2cDbar_eq_coverSection _ _ _ _ _ (typeSec hm (pathCharts B t)) 2 (δ 0)

/-- **For `J_t = J_0` the section is the Cauchy–Riemann section for `J_0`.** -/
theorem pathSection_of_eq {t : ℝ} (h : P.J t = P.J 0) :
    pathSection h0 h1 g c hm B hcov hs t = typeDbar h0 h1 g c hm (pathCharts B 0) hcov (hs 0) := by
  have e : ∀ i, (B i).pathVal t = ((B i).at 0).crVal := fun i => (B i).pathVal_of_eq h
  rw [typeDbar_eq_coverSection]
  unfold pathSection
  simp only [e]

/-- For `J_t = J_1` it is the section for `t = 1`. -/
theorem pathSection_of_eq_one {t : ℝ} (h : P.J t = P.J 1) :
    pathSection h0 h1 g c hm B hcov hs t = pathSection h0 h1 g c hm B hcov hs 1 := by
  have e : ∀ i, (B i).pathVal t = (B i).pathVal 1 := fun i => funext fun q =>
    ((B i).pathVal_eq_change h q).trans ((B i).pathVal_eq_change (t' := 1) rfl q).symm
  unfold pathSection
  simp only [e]

/-- The section `F(t, (i, p)) = (t, (i, s_i(t, p)))` over `[0, 1] × X`. -/
def pathArc : ((pathModel h0 h1 g c hm B hcov hs 0).cubeSEP 1).Obj → ((pathModel h0 h1 g c hm B hcov hs 0).cubeSEP 1).W :=
  arcSection (pathSection h0 h1 g c hm B hcov hs) (isSection_pathSection h0 h1 g c hm B hcov hs)

/-! ### The change of the bundle -/

theorem change_equivariant (i j : TypeIndex h0 h1 g c hm (pathCharts B 0))
    (a : (typeLU hm (pathCharts B 0) i).toUniformizer.Trans (typeLU hm (pathCharts B 0) j).toUniformizer)
    (w : ((B i.1).at 1).data.rep.L a.src) :
    (typeT hm (pathCharts B 0)).T i j a ((B i.1).change 1 0 a.src w) =
      (B j.1).change 1 0 a.tgt ((typeT hm (pathCharts B 1)).T i j a w) :=
  PathChart.trans_change 1 0 (SubGCT.trOf (isOpen_typeObj hm) a) w

/-- The data of the bundle for `J_1` over the uniformizers of the family for `J_0`: the uniformizers are the same. -/
abbrev endData (i : TypeIndex h0 h1 g c hm (pathCharts B 0)) :
    GwIsoBunData (typeLU hm (pathCharts B 0) i).toUniformizer ((B i.1).at 1).F := typeData hm (pathCharts B 1) i

/-- The transitions of the bundle for `J_1`. -/
abbrev endT : G2cCocycle (Φ := fun i => (typeLU hm (pathCharts B 0) i).toUniformizer) (endData h0 h1 g c hm B) :=
  typeT hm (pathCharts B 1)

include hs in
theorem endT_trans : G2cTrans (endT h0 h1 g c hm B) (typeConstruction hm h0 h1 g c) (typeLU_mem hm (pathCharts B 0)) :=
  type_trans hm (pathCharts B 1) (hs 1)

/-- The changes of the fibres are isomorphisms of strong bundles. -/
theorem exists_iso_pieceChange (i : TypeIndex h0 h1 g c hm (pathCharts B 0)) :
    ∃ Θ' : (typeData hm (pathCharts B 0) i).K → (endData h0 h1 g c hm B i).K,
      (endData h0 h1 g c hm B i).B.IsStrongBundleIso (typeData hm (pathCharts B 0) i).B id
        (pieceChange (Ψ := typeLU hm (pathCharts B 0)) (D := typeData hm (pathCharts B 0)) (D' := endData h0 h1 g c hm B)
          (fun i => (B i.1).change 1 0) i) id Θ' :=
  exists_iso_pieceChange_sub (isOpen_typeObj hm) (Φ := liftedLU hm (pathCharts B 0)) (D := liftedData hm (pathCharts B 0))
    (D' := liftedData hm (pathCharts B 1)) (fun i => (B i).change 1 0) (fun i => ⟨_, (B i).isStrongBundleIso_change 1 0⟩) i

/-- **The functor from the model for `J_1` to the model for `J_0`**, `(i, w) ↦ (i, Θ_i(w))`, where
`Θ_i` is the change of the fibre for `J_1` to the fibre for `J_0`. -/
def pathEquivalence : pathModel h0 h1 g c hm B hcov hs 1 ⟶ pathModel h0 h1 g c hm B hcov hs 0 :=
  coverChangeMap (type_cov hm (pathCharts B 0) hcov) (typeT hm (pathCharts B 0)) (endT h0 h1 g c hm B)
    (typeConstruction hm h0 h1 g c) (typeLU_mem hm (pathCharts B 0)) (type_trans hm (pathCharts B 0) (hs 0))
    (endT_trans h0 h1 g c hm B hs) (fun i => (B i.1).change 1 0) (exists_iso_pieceChange h0 h1 g c hm B)
    (change_equivariant h0 h1 g c hm B)

/-- **It is a strong bundle equivalence.** -/
theorem equivalences_pathEquivalence : SEP.equivalences (pathEquivalence h0 h1 g c hm B hcov hs) :=
  equivalences_coverChangeMap _ _ _ _ _ _ _ _ _ _

/-- **It carries the Cauchy–Riemann section for `J_1` to `s(1, ·)`.** -/
theorem pathEquivalence_typeDbar (x : (pathModel h0 h1 g c hm B hcov hs 1).Obj) :
    (SEP.Hom.Φ (pathEquivalence h0 h1 g c hm B hcov hs)).obj (typeDbar h0 h1 g c hm (pathCharts B 1) hcov (hs 1) x) =
      pathSection h0 h1 g c hm B hcov hs 1 ((SEP.Hom.ϕ (pathEquivalence h0 h1 g c hm B hcov hs)).obj x) := by
  rw [typeDbar_eq_coverSection]
  exact coverChangeMap_coverSection (type_cov hm (pathCharts B 0) hcov) (typeT hm (pathCharts B 0)) (endT h0 h1 g c hm B)
    (typeConstruction hm h0 h1 g c) (typeLU_mem hm (pathCharts B 0)) (type_trans hm (pathCharts B 0) (hs 0))
    (endT_trans h0 h1 g c hm B hs) (fun i => (B i.1).change 1 0) (exists_iso_pieceChange h0 h1 g c hm B)
    (change_equivariant h0 h1 g c hm B) (fun i => ((B i.1).at 1).crVal) x

/-! ### The sc-Fredholm property -/

variable (hest₀ : ∀ i, ((B i).at 0).V.CRSectionEstimates ((B i).at 0).short)
  (hest₁ : ∀ i, ((B i).at 1).V.CRSectionEstimates ((B i).at 1).short) [Nontrivial E]

/-- **The sections `s_i(t, p)` over `ℝ × O_i` are tame sc-Fredholm sections** of the pull-back of the bundle for `J_0`. -/
def PathSectionsFredholm (B : κ → PathChart m δ P) : Prop :=
  ∀ i, IsTameFredholmArc ((B i).at 0).data.B (fun t q => ((B i).at 0).data.lift q ((B i).pathVal t q))
    fun _ q => ((B i).at 0).data.p_lift q _

/-- The property of the sections `s_i` over `ℝ × O_i` follows from Propositions 4.7, 4.23 and 4.25 for them. -/
theorem pathSectionsFredholm_of_chartProps (B : κ → PathChart m δ P)
    (h47 : ∀ i, haveI := MPolyfold.paracompactSpace_prod (rnPolyfold 1) ((B i).at 0).unif.P
      haveI := ((B i).at 0).data.B.paracompactSpace_pullback ((rnPolyfold 1).prod ((B i).at 0).unif.P)
        (Prod.snd : (Fin 1 → ℝ) × ((B i).at 0).unif.O → ((B i).at 0).unif.O)
      Prop_4_7_section (((B i).at 0).data.B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) _))
        (pullbackLift (Prod.snd : (Fin 1 → ℝ) × ((B i).at 0).unif.O → ((B i).at 0).unif.O)
          (fun z => ((B i).at 0).data.lift z.2 ((B i).pathVal (z.1 0) z.2)) fun z => ((B i).at 0).data.p_lift z.2 _))
    (h : ∀ i, haveI := MPolyfold.paracompactSpace_prod (rnPolyfold 1) ((B i).at 0).unif.P
      haveI := ((B i).at 0).data.B.paracompactSpace_pullback ((rnPolyfold 1).prod ((B i).at 0).unif.P)
        (Prod.snd : (Fin 1 → ℝ) × ((B i).at 0).unif.O → ((B i).at 0).unif.O)
      ∀ z ∈ ((rnPolyfold 1).prod ((B i).at 0).unif.P).smoothSet,
        ChartProps (B := ((B i).at 0).data.B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) _))
          (pullbackLift (Prod.snd : (Fin 1 → ℝ) × ((B i).at 0).unif.O → ((B i).at 0).unif.O)
            (fun z => ((B i).at 0).data.lift z.2 ((B i).pathVal (z.1 0) z.2)) fun z => ((B i).at 0).data.p_lift z.2 _) z) :
    PathSectionsFredholm B := fun i => by
  have := MPolyfold.paracompactSpace_prod (rnPolyfold 1) ((B i).at 0).unif.P
  have := ((B i).at 0).data.B.paracompactSpace_pullback ((rnPolyfold 1).prod ((B i).at 0).unif.P)
    (Prod.snd : (Fin 1 → ℝ) × ((B i).at 0).unif.O → ((B i).at 0).unif.O)
  exact (isScFredholmSection_of_chartProps (h47 i) (h i)).2

include hest₀ in
/-- The Cauchy–Riemann section for `J_0` is a tame sc-Fredholm section. -/
theorem tame_typeDbar : (pathModel h0 h1 g c hm B hcov hs 0).B.IsScFredholmSectionTame
    (typeDbar h0 h1 g c hm (pathCharts B 0) hcov (hs 0)) :=
  (g2cCR_theorem_1_11 (isZhou_type hm) (isEffective_type hm) _ _ _ _ _
    (type_crProps h0 h1 g c hm (pathCharts B 0) hcov (hs 0) hest₀)).1

include hest₁ in
/-- **The section `s(1, ·)` is a tame sc-Fredholm section.** -/
theorem tame_pathSection_one : (pathModel h0 h1 g c hm B hcov hs 0).B.IsScFredholmSectionTame
    (pathSection h0 h1 g c hm B hcov hs 1) := by
  refine isScFredholmSectionTame_coverSection.2 fun i => ?_
  exact isScFredholmSectionTame_pieceChange (Ψ := typeLU hm (pathCharts B 0)) (D := typeData hm (pathCharts B 0))
    (D' := endData h0 h1 g c hm B) (c := fun i => (B i.1).change 1 0) (exists_iso_pieceChange h0 h1 g c hm B)
    (i := i) (v' := ((B i.1).at 1).crVal)
    (isScFredholmSection_of_chartProps (prop_4_7_section (hest₁ i.1))
      fun _ hx => GoodData.UniformizingDomain.chartProps (hest₁ i.1) hx).2

include hest₁ in
/-- **`s(1, ·)` is an sc-Fredholm section functor.** -/
theorem isScFredholmSectionFunctor_pathSection_one : (pathModel h0 h1 g c hm B hcov hs 0).E.IsScFredholmSectionFunctor
    (pathSection h0 h1 g c hm B hcov hs 1) :=
  have h := tame_pathSection_one h0 h1 g c hm B hcov hs hest₁
  ⟨⟨h.isScSmooth, isFunctorialSection_pathSection h0 h1 g c hm B hcov hs 1⟩, h.toIsScFredholmSection⟩

/-- **The arc of sc-Fredholm sections from the Cauchy–Riemann section for `J_0` to `s(1, ·)`.** -/
def pathHomotopy (hloc : PathSectionsFredholm B)
    (hc : ((pathModel h0 h1 g c hm B hcov hs 0).cubeSEP 1).E.HasCompactSolutionSetEp (pathArc h0 h1 g c hm B hcov hs)) :
    SectionHomotopy (tame_typeDbar h0 h1 g c hm B hcov hs hest₀).isScSmooth.1
      (tame_pathSection_one h0 h1 g c hm B hcov hs hest₁).isScSmooth.1 :=
  coverHomotopy (type_cov hm (pathCharts B 0) hcov) (typeT hm (pathCharts B 0)) (typeConstruction hm h0 h1 g c)
    (typeLU_mem hm (pathCharts B 0)) (type_trans hm (pathCharts B 0) (hs 0))
    (v := fun t i => (B i.1).pathVal t) (pathVal_equivariant h0 h1 g c hm B)
    (tame_typeDbar h0 h1 g c hm B hcov hs hest₀) (tame_pathSection_one h0 h1 g c hm B hcov hs hest₁)
    (fun _ ht => pathSection_of_eq h0 h1 g c hm B hcov hs (P.J_of_le ht.le))
    (fun _ ht => pathSection_of_eq_one h0 h1 g c hm B hcov hs (P.J_of_ge ht.le)) 
    (isTameFredholmArc_sub (isOpen_typeObj hm) (Φ := liftedLU hm (pathCharts B 0)) (D := liftedData hm (pathCharts B 0))
      (v := fun t i => (B i).pathVal t) hloc) hc

theorem pathHomotopy_F (hloc : PathSectionsFredholm B) (hc) :
    (pathHomotopy h0 h1 g c hm B hcov hs hest₀ hest₁ hloc hc).F = pathArc h0 h1 g c hm B hcov hs := rfl

/-! ### Compactness -/

/-- **The solution set of the arc is compact**, if the pairs `(t, [α])` with `∂̄_{J_t} α = 0` form a compact subset of
`[0, 1] × Z`. -/
theorem compact_pathArc_of_isCompact
    (hK : IsCompact (X := unitInterval × (liftedGCT hm).toGroupoidStr.OrbitSpace)
      {p | ∃ a : (stableMaps om m δ).Obj, (liftedGCT hm).toGroupoidStr.π a = p.2 ∧ HasInvariants h0 h1 g c a.1 ∧
        stableCR (P.J p.1) a.1 = 0}) :
    ((pathModel h0 h1 g c hm B hcov hs 0).cubeSEP 1).E.HasCompactSolutionSetEp (pathArc h0 h1 g c hm B hcov hs) := by
  let S := g2cStructure (isZhou_type hm) (isEffective_type hm) (typeBundleUniformizers h0 h1 g c hm (pathCharts B 0) hcov (hs 0))
    (type_proposition_3_39 h0 h1 g c hm (pathCharts B 0) hcov (hs 0)) (typeCover h0 h1 g c hm (pathCharts B 0) hcov (hs 0))
  have hemb := SubGCT.isOpenEmbedding_subOrbitMap (isOpen_typeObj (h0 := h0) (h1 := h1) (g := g) (c := c) hm)
  have hγ := hemb.comp S.γ.isOpenEmbedding
  refine hasCompactSolutionSetEp_arcSection _ _ hγ hK ?_ ?_
  · rintro ⟨t, z⟩ ⟨a, rfl, ha, -⟩
    obtain ⟨y, hy⟩ := S.γ.surjective ((typeGCT hm h0 h1 g c).toGroupoidStr.π ⟨a, ha⟩)
    exact ⟨y, (congrArg _ hy).trans rfl⟩
  · rintro t ⟨⟨i⟩, q⟩
    have h1' : (⟨⟨i⟩, q⟩ : (pathModel h0 h1 g c hm B hcov hs 0).Obj) ∈
        solutionSet (pathModel h0 h1 g c hm B hcov hs 0).P (pathSection h0 h1 g c hm B hcov hs t) ↔
          (B i.1).pathVal t q = 0 := mem_solutionSet_coverSection _ _ _ _ _ _ _ _
    refine (h1'.trans ((PathChart.pathVal_eq_zero_iff _ _ _).trans (crVal_eq_zero_iff (A := (B i.1).at t) q))).trans ?_
    constructor
    · intro h
      exact ⟨((B i.1).at 0).unif.obj q, rfl, i.2 q, h⟩
    · rintro ⟨a, ha, -, h⟩
      obtain ⟨φ, hφ, hφ'⟩ := (liftedGCT hm).toGroupoidStr.π_eq_π_iff.1 ha
      exact (stableCR_eq_zero_iff_of_iso (morIso (show (stableMaps om m δ).Mor from φ)
        (x := a) (y := ((B i.1).at 0).unif.obj q) hφ hφ')).2 h

end Path

section Compact

variable [CompactSpace Q] [Nontrivial E] (h213 : Theorem_2_13 Unit .exponential) (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi)
  (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) {κ : Type} (B : κ → PathChart m δ P)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (B i).V.Space), Nonempty (StableMap.Iso γ (fam (B i).hT (par x))))

include h213 hmono hlt in
/-- **The solution set of the arc is compact**, by Gromov compactness for the path `J_t`. -/
theorem compact_pathArc :
    ((pathModel h0 h1 g c D.metrizable_natTop B hcov (fun t => D.liftedTransitionsSmooth (pathCharts B t))
      0).cubeSEP 1).E.HasCompactSolutionSetEp (pathArc h0 h1 g c D.metrizable_natTop B hcov
        fun t => D.liftedTransitionsSmooth (pathCharts B t)) := by
  refine compact_pathArc_of_isCompact h0 h1 g c D.metrizable_natTop B hcov _ ?_
  have h2 : {p : unitInterval × (liftedGCT D.metrizable_natTop).toGroupoidStr.OrbitSpace |
      ∃ a : (stableMaps om m δ).Obj, (liftedGCT D.metrizable_natTop).toGroupoidStr.π a = p.2 ∧ HasInvariants h0 h1 g c a.1 ∧
        stableCR (P.J p.1) a.1 = 0} =
      {p | ∃ a : (stableMaps om m δ).Obj, (stableMaps om m δ).π a = p.2 ∧ HasInvariants h0 h1 g c a.1 ∧
        IsJHolMap (P.J p.1) a.1.dom a.1.u} :=
    Set.ext fun p => exists_congr fun a => and_congr_right fun _ => and_congr_right fun _ =>
      stableCR_eq_zero_iff_isJHolMap (P.compatible _) le_rfl h0 h1
  exact (congrArg (fun s => IsCompact (X := unitInterval × (liftedGCT D.metrizable_natTop).toGroupoidStr.OrbitSpace) s) h2).mpr
    (P.toCompatiblePath.isCompact_holomorphicClasses h213 hmono hlt D g c)

end Compact

end GWMemoir.General
