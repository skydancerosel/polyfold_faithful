import GWMemoir.General.ConstantSolutions

/-!
# The solution set of `∂̄_J` for class `0`, genus `0` and three marked points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.8, 1.11 and 4.6.

Let `Z = Z_{0,3,0}` be the space of the stable maps of genus `0` with three marked points and of class `0`, and let `J` be compatible with
`ω`.  The solution set of the section `∂̄_J` of `W → Z` consists of the classes of the constant maps on `S²` with three marked points.  The map
`q ↦ [S², e₀, e₁, e₂, q]` is a homeomorphism of `Q` onto the solution set, with inverse `ev₁ = ev₂ = ev₃`, and the isotropy groups at the points of
the solution set are trivial.  The section is `gwSection`, for every covering, as it occurs in `IsGromovWittenMap`.

* `constantObj`, **`constantClass`**: the constant maps as objects over `Z` and their classes;
* **`solutionSet_gwSection_constant`**: the solution set is the set of these classes;
* `typeEv_constantClass`, **`typeEv_eq_of_mem_solutionSet`**: the evaluation maps on the solution set;
* `continuous_constantClass`, **`constantHomeomorph`**: the homeomorphism of `Q` with the solution set;
* **`subsingleton_iso_of_mem_solutionSet`**, **`subsingleton_isotropy_of_mem_solutionSet`**: the isotropy groups are trivial, for the stable maps and
  in the ep-groupoid on which the section is represented.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
  Polyfold.SBLocalization
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GoodData GoodData.UniformizingDomain LiftedChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] [Nontrivial E]
  {om : SymplecticForm E Q} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}
  (hJ : IsCompatible om J) (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
  (D : PolyfoldData (goodUniformizers om 3 δ) (goodCS om 3 δ))

/-! ## 1. The classes of the constant maps -/

/-- **The constant map `q` on `S²` with the marked points `e₀, e₁, e₂`**, as an object over `Z_{0,3,0}`. -/
def constantObj (q : Q) : (typeGCT D.metrizable_natTop h0 h1 0 0).Obj :=
  (⟨(constStableMap om q 3 (δ 0), none), hasInvariants_constStableMap h0 h1 q⟩ : typeObj om 3 h0 h1 0 0)

/-- **The class `[S², e₀, e₁, e₂, q]`** in `Z_{0,3,0}`. -/
def constantClass (q : Q) : (typeGCT D.metrizable_natTop h0 h1 0 0).toGroupoidStr.OrbitSpace :=
  (typeGCT D.metrizable_natTop h0 h1 0 0).toGroupoidStr.π (constantObj h0 h1 D q)

@[simp] lemma typeLabel_constantObj (q : Q) :
    (typeLabel om 3 δ D.metrizable_natTop).obj (constantObj h0 h1 D q) = constStableMap om q 3 (δ 0) := rfl

/-- Two objects over `Z_{g,m,A}` have the same class if and only if the stable maps are isomorphic. -/
theorem type_π_eq_iff {m : ℕ} {D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)} {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi} {g : ℤ}
    {c : Module.Dual ℝ (DeRhamH2 E Q)} (a b : (typeGCT D.metrizable_natTop h0 h1 g c).Obj) :
    (typeGCT D.metrizable_natTop h0 h1 g c).toGroupoidStr.π a = (typeGCT D.metrizable_natTop h0 h1 g c).toGroupoidStr.π b ↔
      Nonempty (StableMap.Iso ((typeLabel om m δ D.metrizable_natTop).obj a) ((typeLabel om m δ D.metrizable_natTop).obj b)) := by
  have h := (liftedGCT D.metrizable_natTop).toGroupoidStr.injective_orbitMap_fullSubInclusion (typeObj om m h0 h1 g c)
  refine h.eq_iff.symm.trans ?_
  exact namedCategory_π_eq_iff le_rfl (show typeObj om m h0 h1 g c from a).1 (show typeObj om m h0 h1 g c from b).1

include hJ in
/-- An object over `Z_{0,3,0}` with `∂̄_J = 0` is isomorphic to a constant map on `S²`. -/
theorem exists_iso_const_of_stableCR {a : (typeGCT D.metrizable_natTop h0 h1 0 0).Obj}
    (ha : stableCR J ((typeLabel om 3 δ D.metrizable_natTop).obj a) = 0) :
    ∃ q, Nonempty (StableMap.Iso ((typeLabel om 3 δ D.metrizable_natTop).obj a) (constStableMap om q 3 (δ 0))) := by
  have hi : HasInvariants h0 h1 0 0 ((typeLabel om 3 δ D.metrizable_natTop).obj a) := (show typeObj om 3 h0 h1 0 0 from a).2
  refine exists_iso_constStableMap le_rfl h0 h1.le hJ.isTame ((stableCR_eq_zero_iff_isJHolMap hJ le_rfl h0 h1).1 ha) hi.1 ?_
  rw [hi.2]; rfl

/-! ## 2. The solution set -/

variable {κ : Type} (A : κ → LiftedChart om 3 δ J)
  (hcov : ∀ γ : StableMap om 3 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)

include hJ in
/-- **The solution set of `∂̄_J` in `Z_{0,3,0}`** is `{[S², e₀, e₁, e₂, q] | q ∈ Q}`. -/
theorem solutionSet_gwSection_constant :
    (gwSection h0 h1 0 0 D A hcov hest).1.solutionSet = range (constantClass (om := om) h0 h1 D) := by
  refine (solutionSet_typeCRSection h0 h1 0 0 D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).trans ?_
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨q, hq⟩ := exists_iso_const_of_stableCR hJ h0 h1 D ha
    exact ⟨q, ((type_π_eq_iff a (constantObj h0 h1 D q)).2 hq).symm⟩
  · rintro ⟨q, rfl⟩
    exact ⟨constantObj h0 h1 D q, stableCR_constStableMap J q, rfl⟩

/-- **`ev_i([S², e₀, e₁, e₂, q]) = q`.** -/
theorem typeEv_constantClass (q : Q) (i : Fin 3) :
    ((typeEv h0 h1 0 0 D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).toFun (constantClass h0 h1 D q)).down i = q := rfl

include hJ hest in
/-- **On the solution set `ev₁ = ev₂ = ev₃`**, and a point is the class of the constant map with this value. -/
theorem typeEv_eq_of_mem_solutionSet {z : (typeGCT D.metrizable_natTop h0 h1 0 0).toGroupoidStr.OrbitSpace}
    (hz : z ∈ (gwSection h0 h1 0 0 D A hcov hest).1.solutionSet) (i j : Fin 3) :
    ((typeEv h0 h1 0 0 D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).toFun z).down i =
        ((typeEv h0 h1 0 0 D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).toFun z).down j ∧
      constantClass h0 h1 D
        (((typeEv h0 h1 0 0 D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).toFun z).down i) = z := by
  rw [solutionSet_gwSection_constant hJ h0 h1 D A hcov hest] at hz
  obtain ⟨q, rfl⟩ := hz
  exact ⟨rfl, rfl⟩

/-- `q ↦ [S², e₀, e₁, e₂, q]` is injective. -/
theorem injective_constantClass : Injective (constantClass (om := om) h0 h1 D) := fun q q' h => by
  exact constStableMap_iso_iff.1 ((type_π_eq_iff (constantObj h0 h1 D q) (constantObj h0 h1 D q')).1 h)

include hJ in
/-- **`ev_i` maps the solution set bijectively onto `Q`.** -/
theorem bijOn_typeEv_solutionSet (i : Fin 3) :
    BijOn (fun z => ((typeEv h0 h1 0 0 D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).toFun z).down i)
      (gwSection h0 h1 0 0 D A hcov hest).1.solutionSet univ := by
  refine ⟨fun _ _ => mem_univ _, fun z hz z' hz' h => ?_, fun q _ => ⟨constantClass h0 h1 D q, ?_, rfl⟩⟩
  · rw [← (typeEv_eq_of_mem_solutionSet hJ h0 h1 D A hcov hest hz i i).2, ← (typeEv_eq_of_mem_solutionSet hJ h0 h1 D A hcov hest hz' i i).2]
    exact congrArg _ h
  · rw [solutionSet_gwSection_constant hJ h0 h1 D A hcov hest]; exact mem_range_self q

include hJ hmono hlt A hcov hest in
/-- **`q ↦ [S², e₀, e₁, e₂, q]` is an embedding.** -/
theorem isClosedEmbedding_constantClass : Topology.IsClosedEmbedding (constantClass (om := om) h0 h1 D) := by
  have hK : IsCompact (range (constantClass (om := om) h0 h1 D)) := by
    rw [← solutionSet_gwSection_constant hJ h0 h1 D A hcov hest]
    exact gwSection_hasCompactSolutionSet hJ h0 h1 hmono hlt 0 0 D A hcov hest
  have : CompactSpace (range (constantClass (om := om) h0 h1 D)) := isCompact_iff_compactSpace.1 hK
  let e := Equiv.ofInjective _ (injective_constantClass (om := om) h0 h1 D)
  have he : Continuous e.symm := by
    have h2 : Continuous fun z : range (constantClass (om := om) h0 h1 D) =>
        ((typeEv h0 h1 0 0 D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).toFun z.1).down 0 :=
      (continuous_apply (0 : Fin 3)).comp (continuous_uliftDown.comp
        ((ScMap.remark_16_1_9 (typeEv h0 h1 0 0 D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A))).1.comp continuous_subtype_val))
    refine h2.congr fun z => ?_
    obtain ⟨q, rfl⟩ := e.surjective z
    rw [e.symm_apply_apply]; rfl
  have hc : Continuous e := (he.isClosedMap.isQuotientMap he e.symm.surjective).continuous_iff.2 (by
    rw [show e ∘ e.symm = id from funext e.apply_symm_apply]; exact continuous_id)
  exact (continuous_subtype_val.comp hc).isClosedEmbedding (injective_constantClass h0 h1 D)

/-- **The homeomorphism `q ↦ [S², e₀, e₁, e₂, q]` of `Q` with the solution set.** -/
def constantHomeomorph : Q ≃ₜ (gwSection h0 h1 0 0 D A hcov hest).1.solutionSet :=
  (isClosedEmbedding_constantClass hJ h0 h1 hmono hlt D A hcov hest).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (solutionSet_gwSection_constant hJ h0 h1 D A hcov hest).symm)

@[simp] theorem constantHomeomorph_apply (q : Q) :
    (constantHomeomorph hJ h0 h1 hmono hlt D A hcov hest q).1 = constantClass h0 h1 D q := rfl

/-- **The inverse is `ev_i`**, for every `i`. -/
theorem constantHomeomorph_symm_apply (z : (gwSection h0 h1 0 0 D A hcov hest).1.solutionSet) (i : Fin 3) :
    (constantHomeomorph hJ h0 h1 hmono hlt D A hcov hest).symm z =
      ((typeEv h0 h1 0 0 D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).toFun z.1).down i := by
  refine (Equiv.symm_apply_eq (constantHomeomorph hJ h0 h1 hmono hlt D A hcov hest).toEquiv).2 (Subtype.ext ?_)
  exact (typeEv_eq_of_mem_solutionSet hJ h0 h1 D A hcov hest z.2 i i).2.symm

/-! ## 3. The isotropy groups -/

/-- A morphism of the category of stable maps is determined by its source and target, if there is at most one isomorphism between them. -/
private theorem mor_eq_of_subsingleton {m : ℕ} {x y : (stableMaps om m δ).Obj} (h : Subsingleton (StableMap.Iso x.1 y.1))
    {φ ψ : (stableMaps om m δ).Mor} (h1 : (stableMaps om m δ).toGroupoidStr.src φ = x) (h2 : (stableMaps om m δ).toGroupoidStr.tgt φ = y)
    (h3 : (stableMaps om m δ).toGroupoidStr.src ψ = x) (h4 : (stableMaps om m δ).toGroupoidStr.tgt ψ = y) : φ = ψ := by
  obtain ⟨⟨α, β, f⟩, n, n'⟩ := φ
  obtain ⟨⟨α', β', f'⟩, k, k'⟩ := ψ
  subst h1; subst h2
  obtain rfl : α' = α := congrArg Prod.fst h3
  obtain rfl : k = n := congrArg Prod.snd h3
  obtain rfl : β' = β := congrArg Prod.fst h4
  obtain rfl : k' = n' := congrArg Prod.snd h4
  obtain rfl : f = f' := h.elim f f'
  rfl

/-- The functor from the ep-groupoid `X_Ψ` to the category is injective on isotropy groups. -/
private theorem subsingleton_isotropy_of_modelFunctor {C : GCT.{1}} (S : C.PolyfoldConstruction) {ι : Type 1} (Ψ : ι → S.Unif)
    {x : S.ModelObj Ψ} (h : Subsingleton (C.toGroupoidStr.Isotropy ((S.modelFunctor Ψ).obj x))) :
    Subsingleton ((S.modelEP Ψ).X.Isotropy x) := by
  refine ⟨fun f g => GroupoidStr.Isotropy.ext ?_⟩
  refine (GroupoidFunctor.faithful_iff _).1 (S.modelFunctor_faithful Ψ) _ _ (f.src_val.trans g.src_val.symm)
    (f.tgt_val.trans g.tgt_val.symm) ?_
  have e : ∀ k : (S.modelEP Ψ).X.Isotropy x, (S.modelFunctor Ψ).mor k.val =
      (⟨(S.modelFunctor Ψ).mor k.val, ((S.modelFunctor Ψ).src_mor _).trans (congrArg _ k.src_val),
        ((S.modelFunctor Ψ).tgt_mor _).trans (congrArg _ k.tgt_val)⟩ : C.toGroupoidStr.Isotropy ((S.modelFunctor Ψ).obj x)).val :=
    fun _ => rfl
  rw [e f, e g, h.elim ⟨(S.modelFunctor Ψ).mor f.val, _, _⟩ ⟨(S.modelFunctor Ψ).mor g.val, _, _⟩]

include hJ hest in
/-- **The automorphism groups of the solutions are trivial.** -/
theorem subsingleton_iso_of_mem_solutionSet {a : (typeGCT D.metrizable_natTop h0 h1 0 0).Obj}
    (ha : (typeGCT D.metrizable_natTop h0 h1 0 0).toGroupoidStr.π a ∈ (gwSection h0 h1 0 0 D A hcov hest).1.solutionSet) :
    Subsingleton (StableMap.Iso ((typeLabel om 3 δ D.metrizable_natTop).obj a) ((typeLabel om 3 δ D.metrizable_natTop).obj a)) := by
  rw [solutionSet_gwSection_constant hJ h0 h1 D A hcov hest] at ha
  obtain ⟨q, hq⟩ := ha
  obtain ⟨f⟩ := (type_π_eq_iff a (constantObj h0 h1 D q)).1 hq.symm
  exact subsingleton_aut_of_iso_constStableMap f

include hJ in
/-- **The isotropy groups of the solutions in the category of stable maps are trivial.** -/
theorem subsingleton_isotropy_typeGCT {a : (typeGCT D.metrizable_natTop h0 h1 0 0).Obj}
    (ha : (typeGCT D.metrizable_natTop h0 h1 0 0).toGroupoidStr.π a ∈ (gwSection h0 h1 0 0 D A hcov hest).1.solutionSet) :
    Subsingleton ((typeGCT D.metrizable_natTop h0 h1 0 0).toGroupoidStr.Isotropy a) := by
  have h := subsingleton_iso_of_mem_solutionSet hJ h0 h1 D A hcov hest ha
  exact ⟨fun f f' => GroupoidStr.Isotropy.ext (Subtype.ext (mor_eq_of_subsingleton
    (x := (show typeObj om 3 h0 h1 0 0 from a).1) (y := (show typeObj om 3 h0 h1 0 0 from a).1) h
    (congrArg Subtype.val f.src_val) (congrArg Subtype.val f.tgt_val)
    (congrArg Subtype.val f'.src_val) (congrArg Subtype.val f'.tgt_val)))⟩

include hJ in
/-- **The isotropy groups at the solutions are trivial** in the ep-groupoid on which `∂̄_J` is represented. -/
theorem subsingleton_isotropy_of_mem_solutionSet
    (x : (typeCRRep h0 h1 0 0 D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).S.A.Obj)
    (hx : (typeCRRep h0 h1 0 0 D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).S.γ
      ((typeCRRep h0 h1 0 0 D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).S.A.X.π x) ∈
        (gwSection h0 h1 0 0 D A hcov hest).1.solutionSet) :
    Subsingleton ((typeCRRep h0 h1 0 0 D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).S.A.X.Isotropy x) := by
  have h := subsingleton_isotropy_typeGCT hJ h0 h1 D A hcov hest (a := ((typeConstruction D.metrizable_natTop h0 h1 0 0).modelFunctor
    ((ofProposition_3_39 (typeBundleUniformizers h0 h1 0 0 D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A))
      (type_proposition_3_39 h0 h1 0 0 D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A))).modelBase
        (typeCover h0 h1 0 0 D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).Ψ)).obj x) hx
  exact subsingleton_isotropy_of_modelFunctor _ _ h

end GWMemoir.General
