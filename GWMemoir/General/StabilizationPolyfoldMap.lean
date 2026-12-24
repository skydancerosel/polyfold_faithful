import GWMemoir.General.StabilizationLift
import GWMemoir.General.Theorem112Section

/-!
# The sc-smooth map `(ev, γ) : Z_{g,m,A} → Q^m × M̄_{g,m}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8: for `2g + m ≥ 3` the map
`γ : Z_{g,m,A} → M̄_{g,m}`, which assigns to the class of a stable map the class of the stabilization of its domain, is
sc-smooth, where `M̄_{g,m}` has the polyfold structure given by the logarithmic gluing profile.

* `Anafunctor.scMapTo`, `Anafunctor.scMapProdTo`: the maps of polyfolds given by local lifts, for a target space homeomorphic to the orbit space.
* `LocalFamily.cls_mem_typeSet`: the members of a family of surfaces have the same type.
* `HasStabilizationFamilies`: every stable map with `2g + m ≥ 3` lies in a `StabilizationFamily`.
* `stabilizationClass`: **the map `γ`** on `Z_{g,m,A}`; `stabilizationClass_eq`: its values.
* **`typeGamma`**: the sc-smooth map `γ`; `toFun_typeGamma`, `toFun_typeGamma_eq`: its values.
* **`typeEvGamma`**: the sc-smooth map `(ev₁, …, ev_m, γ)`; `toFun_typeEvGamma`: its values.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory GCT GroupoidStr
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

universe u v

/-! ## 1. Maps of polyfolds given by local lifts -/

namespace Anafunctor

variable {C C' : GCT.{u}} {A : Anafunctor.{u, v} C.toGroupoidStr C'.toGroupoidStr} {S : C.PolyfoldConstruction}
  {S' : C'.PolyfoldConstruction} {c : S.CoveringFamily} (c' : S'.CoveringFamily)
  (l : ∀ x : S.ModelObj c.Ψ, LocalLift A S' (c.Ψ x.1)) (hx : ∀ x : S.ModelObj c.Ψ, x.2 ∈ (l x).V)
  (hl : ∀ x x', (l x).IsContinuous (l x')) (hZ : S.IsZhou) (hZ' : S'.IsZhou)
  {W : Type u} [TopologicalSpace W] (e₀ : C'.toGroupoidStr.OrbitSpace ≃ₜ W) {f : C.toGroupoidStr.OrbitSpace → W}
  (hf : ∀ s, f (C.toGroupoidStr.π (A.base s)) = e₀ (C'.toGroupoidStr.π (A.obj s)))
  {B : Type u} [TopologicalSpace B] [T2Space B] [ParacompactSpace B] [CompactSpace B] (P : MPolyfold B)
  {ev : C.Obj → B} (hev : ∀ φ : C.Mor, ev (C.toGroupoidStr.src φ) = ev (C.toGroupoidStr.tgt φ))
  (hsm : ∀ Ψ : S.Unif, Ψ.1.P.IsScSmoothMap P fun q => ev (Ψ.1.obj q))
  {e : C.toGroupoidStr.OrbitSpace → B} (he : ∀ a, e (C.toGroupoidStr.π a) = ev a)
  {c₁ : PolyfoldClass C.toGroupoidStr.OrbitSpace} (hc₁ : S.polyfoldClass hZ = c₁)

/-- **The sc-smooth map `(e, f) : |C| → B × W`**, for an sc-smooth map `e` into an M-polyfold `B` and a space `W` which is
homeomorphic to `|C'|`. -/
def scMapProdTo : PolyfoldClass.ScMap c₁ (prodClass P ((S'.polyfoldClass hZ').alongHomeo e₀)) :=
  ((localLifts c' l hx hl).prod P (f := fun x => ev (S.modelObjMap c.Ψ x))
    ((MPolyfold.isScSmoothMap_sigma_iff _).2 fun _ => hsm _)
    (fun φ => (congrArg ev ((S.modelFunctor c.Ψ).src_mor φ).symm).trans
      ((hev _).trans (congrArg ev ((S.modelFunctor c.Ψ).tgt_mor φ))))).scMap
    (p := S.modelPolyfoldStructure c (hZ.model c))
    (q := prodPolyfoldStructure P ((S'.modelPolyfoldStructure (enlarge c c' l) (hZ'.model _)).alongHomeo e₀))
    (f := fun z => (e z, f z))
    ((S.polyfoldClass_eq hZ c).trans hc₁)
    ((prodClass_mk P _).symm.trans (congrArg (fun d => prodClass P (PolyfoldClass.alongHomeo e₀ d)) (S'.polyfoldClass_eq hZ' _)))
    (fun x y hy => (Prod.ext (he (S.modelObjMap c.Ψ y)) (by
        change f (C.toGroupoidStr.π (S.modelObjMap c.Ψ y)) =
          e₀ (C'.toGroupoidStr.π ((l x).target.1.obj ((l x).f (pt c x y))))
        rw [obj_pt hy, ← (l x).base_s _ (pt_mem hy), ← (l x).obj_s _ (pt_mem hy)]
        exact hf _) :
      (e (C.toGroupoidStr.π (S.modelObjMap c.Ψ y)), f (C.toGroupoidStr.π (S.modelObjMap c.Ψ y))) =
        (ev (S.modelObjMap c.Ψ y), ((S'.modelPolyfoldStructure (enlarge c c' l) (hZ'.model _)).alongHomeo e₀).β
        ((S'.modelEP (enlarge c c' l).Ψ).X.π (liftObj c' l x y)))).trans (prodPolyfoldStructure_β_π P _ _ _).symm)

/-- **The sc-smooth map `f : |C| → W`** for a space `W` which is homeomorphic to `|C'|`. -/
def scMapTo : PolyfoldClass.ScMap c₁ ((S'.polyfoldClass hZ').alongHomeo e₀) :=
  (localLifts c' l hx hl).scMap (p := S.modelPolyfoldStructure c (hZ.model c))
    (q := (S'.modelPolyfoldStructure (enlarge c c' l) (hZ'.model _)).alongHomeo e₀) (f := f)
    ((S.polyfoldClass_eq hZ c).trans hc₁) (congrArg (PolyfoldClass.alongHomeo e₀) (S'.polyfoldClass_eq hZ' _))
    fun x y hy => by
      change f (C.toGroupoidStr.π (S.modelObjMap c.Ψ y)) =
        e₀ (C'.toGroupoidStr.π ((l x).target.1.obj ((l x).f (pt c x y))))
      rw [obj_pt hy, ← (l x).base_s _ (pt_mem hy), ← (l x).obj_s _ (pt_mem hy)]
      exact hf _

theorem toFun_scMapTo : (scMapTo c' l hx hl hZ hZ' e₀ hf hc₁).toFun = f := rfl

theorem toFun_scMapProdTo : (scMapProdTo c' l hx hl hZ hZ' e₀ hf P hev hsm he hc₁).toFun = fun z => (e z, f z) := rfl

end Anafunctor

/-! ## 2. The type of the members of a family of surfaces -/

open NodalSurface MarkedSurface

/-- **The members of a family of surfaces have the same type.** -/
theorem LocalFamily.cls_mem_typeSet {L : Type} {γ : MarkedSurface L} (F : LocalFamily γ) (κ : GluingProfile) {o o' : F.O} {g : ℤ}
    {n : L → ℕ} {h1 h2 h1' h2'} (h : Moduli.mk (F.surf κ o) h1 h2 ∈ typeSet g n) :
    Moduli.mk (F.surf κ o') h1' h2' ∈ typeSet g n := by
  have hP : ∀ (o : F.O) (l : L), ((F.surf κ o).P l).ncard = (γ.P l).ncard := fun o l =>
    ncard_image_of_injOn ((MarkedSurface.injOn_marks (c := F.c κ o) F.off_marks).mono (subset_iUnion γ.P l))
  obtain ⟨β, k, k', e, hg, hn⟩ := h
  obtain ⟨φ⟩ := Moduli.mk_eq_iff.1 e
  refine ⟨_, h1', h2', rfl, ?_, fun l => ?_⟩
  · rw [F.arithGenus_of_surf κ o', ← F.arithGenus_of_surf κ o, arithGenus_iso φ.1, hg]
  · rw [hP o' l, ← hP o l, φ.ncard_eq l, hn l]

/-! ## 3. The map `γ` -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ}

open GoodData GoodData.UniformizingDomain

variable (om m δ) in
/-- **Every stable map with `2g + m ≥ 3` lies in a good uniformizing family with a chart for the stabilization of the
domains.** -/
def HasStabilizationFamilies : Prop :=
  ∀ γ : StableMap om m 3 (δ 0), 3 ≤ 2 * γ.dom.arithGenus + m →
    ∃ (B : StabilizationFamily om m δ) (x : B.V.Space), Nonempty (StableMap.Iso γ (fam B.hT (par x)))

section Gamma

variable (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB)) (h3 : 3 ≤ 2 * g + m)

include h3 in
/-- A stabilization of the domain of a stable map of type `(g, A)`. -/
lemma exists_choice_type (a : (typeGCT hm h0 h1 g c).Obj) :
    ∃ s : StabilizationChoice om m δ, s.map = (a : typeObj om m h0 h1 g c).1 :=
  exists_stabilizationChoice _ (by
    rw [(show typeObj om m h0 h1 g c from a).2.1]; exact h3)

/-- The class of a stabilization in `M̄_{g,m}`. -/
def StabilizationChoice.cls (s : StabilizationChoice om m δ) (h : s.map ∈ typeObj om m h0 h1 g c) : ModuliBar g m :=
  ⟨stableCurvesOrbitEquiv _ ((stableCurves (Fin m)).π s.curve), s.mem_moduliBar h.1⟩

/-- **The map `γ : Z_{g,m,A} → M̄_{g,m}`** (Theorem 1.8). -/
def stabilizationClass : (typeGCT hm h0 h1 g c).toGroupoidStr.OrbitSpace → ModuliBar g m :=
  Quotient.lift (fun a : (typeGCT hm h0 h1 g c).Obj => (exists_choice_type h0 h1 g c hm h3 a).choose.cls h0 h1 g c
    ((congrArg (· ∈ typeObj om m h0 h1 g c) (exists_choice_type h0 h1 g c hm h3 a).choose_spec).mpr
      (a : typeObj om m h0 h1 g c).2)) fun a b h => by
    refine Subtype.ext (congrArg (stableCurvesOrbitEquiv _) (StabilizationChoice.π_curve_eq ?_))
    rw [(exists_choice_type h0 h1 g c hm h3 a).choose_spec, (exists_choice_type h0 h1 g c hm h3 b).choose_spec]
    obtain ⟨φ, hs, ht⟩ := h
    exact (stableMaps om m δ).toGroupoidStr.π_eq_π_iff.2
      ⟨(show (stableMaps om m δ).toGroupoidStr.morOn _ from φ).1, congrArg Subtype.val hs, congrArg Subtype.val ht⟩

theorem stabilizationClass_choice (s : StabilizationChoice om m δ) (h : s.map ∈ typeObj om m h0 h1 g c) :
    stabilizationClass h0 h1 g c hm h3 ((typeGCT hm h0 h1 g c).toGroupoidStr.π (⟨s.map, h⟩ : typeObj om m h0 h1 g c)) =
      s.cls h0 h1 g c h := by
  refine Subtype.ext (congrArg (stableCurvesOrbitEquiv _) (StabilizationChoice.π_curve_eq ?_))
  exact congrArg _ (exists_choice_type h0 h1 g c hm h3 (show (typeGCT hm h0 h1 g c).Obj from
    (⟨s.map, h⟩ : typeObj om m h0 h1 g c))).choose_spec

/-- **The value of `γ`** at the class of `(S, j, M, D, u)` is the class of every stabilization of `(S, j, M, D)`. -/
theorem stabilizationClass_eq (a : (typeGCT hm h0 h1 g c).Obj) {γ : MarkedSurface (Fin m)}
    {I : γ.X.S → (show typeObj om m h0 h1 g c from a).1.1.dom.S}
    (h : StabilizesTo (ofOrdered (show typeObj om m h0 h1 g c from a).1.1.dom) γ I) (hγ : γ.Admissible) (hγ' : γ.IsStable) :
    (stabilizationClass h0 h1 g c hm h3 ((typeGCT hm h0 h1 g c).toGroupoidStr.π a)).1 = Moduli.mk γ hγ hγ' :=
  congrArg Subtype.val (stabilizationClass_choice h0 h1 g c hm h3
    ⟨(show typeObj om m h0 h1 g c from a).1, (⟨γ, hγ, hγ'⟩, none), I, h⟩ (show typeObj om m h0 h1 g c from a).2)

/-! ## 4. The local lifts over `Z_{g,m,A}` -/

/-- The surfaces of type `(g, m)` with ordered marked points. -/
abbrev typeCurves (g : ℤ) (m : ℕ) : Set (stableCurves (Fin m)).Obj := curvesIn (typeSet (L := Fin m) g fun _ => 1)

lemma isOpen_typeCurves : IsOpen (X := (stableCurves_orbifoldData (Fin m) .logarithmic).gct.toGroupoidStr.OrbitSpace)
    ((stableCurves_orbifoldData (Fin m) .logarithmic).gct.toGroupoidStr.π '' typeCurves g m) :=
  isOpen_image_curvesIn _ (isOpen_typeSet_moduli g fun _ => 1)

/-- The stabilization maps the stable maps of type `(g, A)` to the surfaces of type `(g, m)`. -/
lemma stabilizationFunctor_mem (s : (stabilizationFunctor om m δ).St)
    (h : (stabilizationFunctor om m δ).base s ∈ typeObj om m h0 h1 g c) : (stabilizationFunctor om m δ).obj s ∈ typeCurves g m :=
  StabilizationChoice.mem_moduliBar (show StabilizationChoice om m δ from s) h.1

namespace StabilizationFamily

variable (B : StabilizationFamily om m δ) (x₀ : B.V.Space) (hx₀ : (uniformizer B.V).obj x₀ ∈ typeObj om m h0 h1 g c)

include hx₀ in
lemma obj_mem (q : (B.unif hm).1.O) : (B.unif hm).1.obj q ∈ typeObj om m h0 h1 g c :=
  typeObj_unif B.uniformizer_mem x₀ q hx₀

include hx₀ in
lemma target_mem (q : (B.lift hm (stableCurves_orbifoldData (Fin m) .logarithmic)).target.1.O) :
    (B.lift hm (stableCurves_orbifoldData (Fin m) .logarithmic)).target.1.obj q ∈ typeCurves g m :=
  LocalFamily.cls_mem_typeSet B.chart.F' .logarithmic
    (StabilizationChoice.mem_moduliBar (B.choice x₀) hx₀.1)

/-- **The local lift of `γ : Z_{g,m,A} → M̄_{g,m}`** on a good uniformizing family of stable maps of type `(g, A)`. -/
def typeLift : LocalLift
    ((stabilizationFunctor om m δ).restrict (C := liftedGCT hm) (C' := (stableCurves_orbifoldData (Fin m) .logarithmic).gct)
      (stabilizationFunctor_mem h0 h1 g c))
    ((stableCurves_orbifoldData (Fin m) .logarithmic).constructionOn (isOpen_typeCurves (m := m) g))
    (SubGCT.unifOn (isOpen_typeObj hm) (liftedConstruction hm) (B.unif hm) (B.obj_mem h0 h1 g c hm x₀ hx₀)) :=
  (B.lift hm (stableCurves_orbifoldData (Fin m) .logarithmic)).restrict (isOpen_typeObj hm) (isOpen_typeCurves (m := m) g)
    (stabilizationFunctor_mem h0 h1 g c) (B.obj_mem h0 h1 g c hm x₀ hx₀) (B.target_mem h0 h1 g c hm x₀ hx₀)
    (B.obj_mem h0 h1 g c hm x₀ hx₀)

theorem isContinuous_typeLift (hTD : ∀ (Ψ Ψ' : (goodUniformizers om m δ).Unif) (h : Ψ.1.Trans Ψ'.1),
      ∃ V, TransGerm (goodUniformizers om m δ) (goodCS om m δ) Ψ Ψ' h V (TD.map Ψ Ψ' h))
    (B' : StabilizationFamily om m δ) (x₁ : B'.V.Space) (hx₁ : (uniformizer B'.V).obj x₁ ∈ typeObj om m h0 h1 g c) :
    (B.typeLift h0 h1 g c hm x₀ hx₀).IsContinuous (B'.typeLift h0 h1 g c hm x₁ hx₁) :=
  (isContinuous_lift hm (stableCurves_orbifoldData (Fin m) .logarithmic) hTD B B').restrict _ _ _ _ _ _

end StabilizationFamily

/-- A choice of a family with a chart for the stabilization near every stable map of type `(g, A)`. -/
structure StabilizationCover (om : SymplecticForm E Q) (m : ℕ) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ)
    (c : Module.Dual ℝ (DeRhamH2 E Q)) where
  fam : typeObj om m h0 h1 g c → StabilizationFamily om m δ
  pt : ∀ a, (fam a).V.Space
  iso : ∀ a, Nonempty (StableMap.Iso a.1.1 (GoodData.fam (fam a).hT (par (pt a))))

include h3 in
theorem exists_stabilizationCover (hS : HasStabilizationFamilies om m δ) : Nonempty (StabilizationCover om m h0 h1 g c) := by
  have h : ∀ a : typeObj om m h0 h1 g c, ∃ (B : StabilizationFamily om m δ) (x : B.V.Space),
      Nonempty (StableMap.Iso a.1.1 (GoodData.fam B.hT (par x))) := fun a =>
    hS a.1.1 (by rw [a.2.1]; exact h3)
  choose B x hx using h
  exact ⟨B, x, hx⟩

namespace StabilizationCover

variable (S : StabilizationCover om m h0 h1 g c)

lemma pt_mem (a : typeObj om m h0 h1 g c) : (uniformizer (S.fam a).V).obj (S.pt a) ∈ typeObj om m h0 h1 g c :=
  (mem_typeObj_of_π ((stableMaps om m δ).toGroupoidStr.π_eq_π_iff.2 ((namedCategory_isomorphic_iff _ _ _).2 (S.iso a)))).1 a.2

/-- The covering family of `Z_{g,m,A}`. -/
def covering : (typeConstruction hm h0 h1 g c).CoveringFamily where
  ι := typeObj om m h0 h1 g c
  Ψ a := SubGCT.unifOn (isOpen_typeObj hm) (liftedConstruction hm) ((S.fam a).unif hm)
    ((S.fam a).obj_mem h0 h1 g c hm (S.pt a) (S.pt_mem h0 h1 g c a))
  cover := eq_univ_of_forall fun z => by
    obtain ⟨a, rfl⟩ := (typeGCT hm h0 h1 g c).toGroupoidStr.surjective_π z
    refine mem_iUnion.2 ⟨a, (GCT.LocalUniformizer.mem_footprint_iff _).2 ⟨S.pt a, ?_⟩⟩
    exact (liftedGCT hm).toGroupoidStr.injective_orbitMap_fullSubInclusion (typeObj om m h0 h1 g c)
      ((stableMaps om m δ).toGroupoidStr.π_eq_π_iff.2 ((namedCategory_isomorphic_iff _ _ _).2 (S.iso a))).symm

/-- The local lifts of `γ` near the points of the covering family. -/
def lifts (x : (typeConstruction hm h0 h1 g c).ModelObj (S.covering h0 h1 g c hm).Ψ) :
    LocalLift ((stabilizationFunctor om m δ).restrict (C := liftedGCT hm) (C' := (stableCurves_orbifoldData (Fin m) .logarithmic).gct)
      (stabilizationFunctor_mem h0 h1 g c))
    ((stableCurves_orbifoldData (Fin m) .logarithmic).constructionOn (isOpen_typeCurves (m := m) g)) ((S.covering h0 h1 g c hm).Ψ x.1) :=
  (S.fam x.1).typeLift h0 h1 g c hm (S.pt x.1) (S.pt_mem h0 h1 g c x.1)

end StabilizationCover

/-- The class of the stabilization is the value of `γ`. -/
lemma stabilizationClass_base (s : ((stabilizationFunctor om m δ).restrict (C := liftedGCT hm)
      (C' := (stableCurves_orbifoldData (Fin m) .logarithmic).gct) (stabilizationFunctor_mem h0 h1 g c)).St) :
    stabilizationClass h0 h1 g c hm h3 ((typeGCT hm h0 h1 g c).toGroupoidStr.π (((stabilizationFunctor om m δ).restrict
      (C := liftedGCT hm) (C' := (stableCurves_orbifoldData (Fin m) .logarithmic).gct) (stabilizationFunctor_mem h0 h1 g c)).base s)) =
    openModuliHomeomorph (stableCurves_orbifoldData (Fin m) .logarithmic) (isOpen_typeSet_moduli g fun _ => 1)
      (((stableCurves_orbifoldData (Fin m) .logarithmic).gctOn (typeCurves g m)).toGroupoidStr.π (((stabilizationFunctor om m δ).restrict
      (C := liftedGCT hm) (C' := (stableCurves_orbifoldData (Fin m) .logarithmic).gct) (stabilizationFunctor_mem h0 h1 g c)).obj s)) :=
  (stabilizationClass_choice h0 h1 g c hm h3 (show StabilizationChoice om m δ from s.1) s.2).trans (Subtype.ext rfl)

/-! ## 5. The map `(ev, γ)` -/

section Main

variable {J : AlmostComplexStructure E Q} {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A) [Nontrivial E] [CompactSpace Q]

/-- **The sc-smooth map `γ : Z_{g,m,A} → M̄_{g,m}`** (Theorem 1.8), `2g + m ≥ 3`. -/
def typeGamma (hTD : ∀ (Ψ Ψ' : (goodUniformizers om m δ).Unif) (h : Ψ.1.Trans Ψ'.1),
      ∃ V, TransGerm (goodUniformizers om m δ) (goodCS om m δ) Ψ Ψ' h V (TD.map Ψ Ψ' h))
    (S : StabilizationCover om m h0 h1 g c) :
    PolyfoldClass.ScMap (typePolyfoldBundle h0 h1 g c hm A hcov hs).polyfold (moduliBarClass .logarithmic g m) :=
  Anafunctor.scMapTo (c := S.covering h0 h1 g c hm)
    ((stableCurves_orbifoldData (Fin m) .logarithmic).covering_on (isOpen_typeCurves (m := m) g)
      (exists_unif_curvesIn (hasUniversalFamilies (Fin m) .logarithmic) (isOpen_typeSet_moduli g fun _ => 1))).some
    (S.lifts h0 h1 g c hm) (fun _ => mem_univ _)
    (fun x x' => (S.fam x.1).isContinuous_typeLift h0 h1 g c hm (S.pt x.1) (S.pt_mem h0 h1 g c x.1) hTD
      (S.fam x'.1) (S.pt x'.1) (S.pt_mem h0 h1 g c x'.1))
    (isZhou_type hm)
    ((stableCurves_orbifoldData (Fin m) .logarithmic).isZhou_on (isOpen_typeCurves (m := m) g)
      (exists_unif_curvesIn (hasUniversalFamilies (Fin m) .logarithmic) (isOpen_typeSet_moduli g fun _ => 1)))
    (openModuliHomeomorph (stableCurves_orbifoldData (Fin m) .logarithmic) (isOpen_typeSet_moduli g fun _ => 1))
    (stabilizationClass_base h0 h1 g c hm h3) (polyfold_bundleOf _ _ _ _).symm

/-- **The sc-smooth map `(ev₁, …, ev_m, γ) : Z_{g,m,A} → Q^m × M̄_{g,m}`** (Theorem 1.8), `2g + m ≥ 3`. -/
def typeEvGamma (hTD : ∀ (Ψ Ψ' : (goodUniformizers om m δ).Unif) (h : Ψ.1.Trans Ψ'.1),
      ∃ V, TransGerm (goodUniformizers om m δ) (goodCS om m δ) Ψ Ψ' h V (TD.map Ψ Ψ' h))
    (S : StabilizationCover om m h0 h1 g c) :
    PolyfoldClass.ScMap (typePolyfoldBundle h0 h1 g c hm A hcov hs).polyfold
      (prodClass (powMPolyfold E Q m) (moduliBarClass .logarithmic g m)) :=
  Anafunctor.scMapProdTo (c := S.covering h0 h1 g c hm)
    ((stableCurves_orbifoldData (Fin m) .logarithmic).covering_on (isOpen_typeCurves (m := m) g)
      (exists_unif_curvesIn (hasUniversalFamilies (Fin m) .logarithmic) (isOpen_typeSet_moduli g fun _ => 1))).some
    (S.lifts h0 h1 g c hm) (fun _ => mem_univ _)
    (fun x x' => (S.fam x.1).isContinuous_typeLift h0 h1 g c hm (S.pt x.1) (S.pt_mem h0 h1 g c x.1) hTD
      (S.fam x'.1) (S.pt x'.1) (S.pt_mem h0 h1 g c x'.1))
    (isZhou_type hm)
    ((stableCurves_orbifoldData (Fin m) .logarithmic).isZhou_on (isOpen_typeCurves (m := m) g)
      (exists_unif_curvesIn (hasUniversalFamilies (Fin m) .logarithmic) (isOpen_typeSet_moduli g fun _ => 1)))
    (openModuliHomeomorph (stableCurves_orbifoldData (Fin m) .logarithmic) (isOpen_typeSet_moduli g fun _ => 1))
    (stabilizationClass_base h0 h1 g c hm h3) (powMPolyfold E Q m)
    (ev := fun a => ULift.up (evObj (typeLabel om m δ hm) a))
    (fun φ => congrArg ULift.up (evObj_src_eq_tgt (typeLabel om m δ hm) φ))
    (fun Ψ => type_unif (h0 := h0) (h1 := h1) (g := g) (c := c) hm
      (p := fun Ψ => Ψ.P.IsScSmoothMap (powMPolyfold E Q m)
        fun x => ULift.up (evObj (stableMapsLabel om m δ) (Ψ.obj x)))
      (fun V => GoodData.isScSmoothMap_ev V) Ψ)
    (e := (typeEv h0 h1 g c hm A hcov hs).toFun) (fun _ => rfl)
    (polyfold_bundleOf _ _ _ _).symm

variable (hTD : ∀ (Ψ Ψ' : (goodUniformizers om m δ).Unif) (h : Ψ.1.Trans Ψ'.1),
      ∃ V, TransGerm (goodUniformizers om m δ) (goodCS om m δ) Ψ Ψ' h V (TD.map Ψ Ψ' h))
  (S : StabilizationCover om m h0 h1 g c)

theorem toFun_typeGamma : (typeGamma h0 h1 g c hm h3 A hcov hs hTD S).toFun = stabilizationClass h0 h1 g c hm h3 := rfl

/-- **The value of `γ`** at the class of `(S, j, M, D, u)` is the class of the stabilization of `(S, j, M, D)`. -/
theorem toFun_typeGamma_eq (a : (typeGCT hm h0 h1 g c).Obj) {γ : MarkedSurface (Fin m)}
    {I : γ.X.S → (show typeObj om m h0 h1 g c from a).1.1.dom.S}
    (h : StabilizesTo (ofOrdered (show typeObj om m h0 h1 g c from a).1.1.dom) γ I) (hγ : γ.Admissible) (hγ' : γ.IsStable) :
    ((typeGamma h0 h1 g c hm h3 A hcov hs hTD S).toFun ((typeGCT hm h0 h1 g c).toGroupoidStr.π a)).1 = Moduli.mk γ hγ hγ' :=
  stabilizationClass_eq h0 h1 g c hm h3 a h hγ hγ'

/-- **The map of the spaces** is `(ev, γ)`. -/
theorem toFun_typeEvGamma : (typeEvGamma h0 h1 g c hm h3 A hcov hs hTD S).toFun =
    fun z => ((typeEv h0 h1 g c hm A hcov hs).toFun z, stabilizationClass h0 h1 g c hm h3 z) := rfl

/-- **The first component** at the class of `(S, j, M, D, u)` is `(u(z₁), …, u(z_m))`. -/
theorem toFun_typeEvGamma_fst (a : (typeGCT hm h0 h1 g c).Obj) (i : Fin m) :
    ((typeEvGamma h0 h1 g c hm h3 A hcov hs hTD S).toFun ((typeGCT hm h0 h1 g c).toGroupoidStr.π a)).1.down i =
      ((typeLabel om m δ hm).obj a).u (((typeLabel om m δ hm).obj a).dom.marked i) := rfl

/-- **The second component** at the class of `(S, j, M, D, u)` is the class of the stabilization of `(S, j, M, D)`. -/
theorem toFun_typeEvGamma_snd (a : (typeGCT hm h0 h1 g c).Obj) {γ : MarkedSurface (Fin m)}
    {I : γ.X.S → (show typeObj om m h0 h1 g c from a).1.1.dom.S}
    (h : StabilizesTo (ofOrdered (show typeObj om m h0 h1 g c from a).1.1.dom) γ I) (hγ : γ.Admissible) (hγ' : γ.IsStable) :
    ((typeEvGamma h0 h1 g c hm h3 A hcov hs hTD S).toFun ((typeGCT hm h0 h1 g c).toGroupoidStr.π a)).2.1 =
      Moduli.mk γ hγ hγ' :=
  stabilizationClass_eq h0 h1 g c hm h3 a h hγ hγ'

end Main

end Gamma

end GWMemoir.General
