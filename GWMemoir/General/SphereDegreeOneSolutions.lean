import GWMemoir.General.SphereDegreeOneIndex
import GWMemoir.General.ConstantIntegralEvaluation
import GWMemoir.General.SphereProductIntegral
import GWMemoir.General.LocalIntegralSection

/-!
# The solutions of the class of the identity of the sphere with three different marked values

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), Definitions 1.3–1.5,
Theorems 1.11 and 1.12, and Theorem 4.6.

Let `Z` be the space of the stable maps to `S²` of genus `0`, with three marked points and of the class `[id]`, and let `ev : Z → (S²)³` be the
evaluation at the marked points.  The solutions of `∂̄ u = 0` in `Z` whose three marked values are different are the classes `[S², e₀, e₁, e₂, M_p]`,
where `M_p` is the Möbius map with `M_p(e_i) = p_i`.  Their surfaces have no nodes, their isotropy groups are trivial, and `ev` maps them
bijectively onto the triples of different points.  The section is `gwSection`, for every covering, as it occurs in `IsGromovWittenMap`.

The last part concerns the form `γ^*1 ∧ ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃`: on the model it is the pull-back of `pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃` by `ev`.  The
statements have the form of the assumptions of `integral_eq_orientedIntegral_of_isOpen`, with `V₀ = U₀ × U₁ × U₂` for pairwise disjoint open sets.

* `P1soSol.exists_smNF`, `P1soSol.nodes_eq_empty`, `P1soSol.subsingleton_aut`, `P1soSol.nonempty_iso`: the solutions with three different values;
* **`hasInvariants_mobius`**: the Möbius maps have genus `0` and the class `[id]`;
* `mobiusObj`, `mobiusClass`, `mobiusClass_mem_solutionSet`, `typeEv_mobiusClass`: the Möbius maps as points of the solution set;
* `p1soSol_of_mem_solutionSet`, `nodes_eq_empty_of_mem_solutionSet`: the points of the solution set;
* **`subsingleton_isotropy_of_injective_ev`**, **`γ_eq_of_modelEv_eq`**, **`exists_solution_modelEv_eq`**: isotropy, injectivity and surjectivity of `ev`;
* `sphereBox`: the products `U₀ × U₁ × U₂`;
* `powProductForm_sphere`, `modelFormValue_pullback`, `modelFormValue_gwGammaProduct`: the product form as a pull-back by `ev`;
* **`integral_gwGammaProduct_of_isOpen`**: the integral over the solution set, for a form supported in an open set of `Q^m`, every genus and every class;
* **`modelFormValue_gwGammaProduct_sphere`**, **`modelFormValue_gwGammaProduct_eq_zero`**: its values on the model.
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

/-! ## 1. The solutions with three different marked values -/

section Maps

variable {k : ℕ} {δ : ℝ} {α β : StableMap omS2 3 k δ}

/-- The values at the marked points as a triple. -/
private lemma triple_eq (h : ∀ i, α.u (α.dom.marked i) = β.u (β.dom.marked i)) : p1cmObjEv α = p1cmObjEv β :=
  Prod.ext (h 0) (Prod.ext (h 1) (h 2))

/-- **A solution with three different marked values is a Möbius map** on the sphere with the marked points `e₀, e₁, e₂`. -/
theorem _root_.GWMemoir.P1soSol.exists_smNF (hk : 3 ≤ k) (h : P1soSol α) (hi : Injective fun i => α.u (α.dom.marked i)) :
    ∃ p, P1ClsSmNF α p := by
  rcases (p1so_nf_iff_of_unif p1ua_unif hk).1 h with (h1 | ⟨s, c, h1⟩) | h1
  · exact h1
  · have h2 := (p1cls_NNF_val h1).2
    have h3 : α.u (α.dom.marked (p1NGhost s 0)) = α.u (α.dom.marked (p1NGhost s 1)) := by
      rw [← p1cls_V_objEv, ← p1cls_V_objEv, h2 0, h2 1]
    have h4 : ∀ s, p1NGhost s 0 ≠ p1NGhost s 1 := by decide
    exact absurd (hi h3) (h4 s)
  · have h2 : α.u (α.dom.marked 1) = α.u (α.dom.marked 0) := (p1cls_DNF_diag h1).1
    exact absurd (hi h2) (by decide)

/-- **The surface of a solution with three different marked values has no nodes.** -/
theorem _root_.GWMemoir.P1soSol.nodes_eq_empty (hk : 3 ≤ k) (h : P1soSol α) (hi : Injective fun i => α.u (α.dom.marked i)) : α.dom.nodes = ∅ := by
  obtain ⟨p, f, -⟩ := h.exists_smNF hk hi
  exact image_eq_empty.1 f.nodes

/-- **The automorphism group of a solution with three different marked values is trivial.** -/
theorem _root_.GWMemoir.P1soSol.subsingleton_aut (hk : 3 ≤ k) (h : P1soSol α) (hi : Injective fun i => α.u (α.dom.marked i)) :
    Subsingleton (StableMap.Iso α α) := by
  obtain ⟨p, f, -⟩ := h.exists_smNF hk hi
  refine ⟨fun a b => ?_⟩
  have h' : ∀ x, a.φ.φ x = b.φ.φ x := fun x => by
    have h1 := sphere3_iso_apply ((f.symm.trans a.φ).trans f) (f.φ x)
    have h2 := sphere3_iso_apply ((f.symm.trans b.φ).trans f) (f.φ x)
    have h3 : ∀ c : α.dom.Iso α.dom, ((f.symm.trans c).trans f).φ (f.φ x) = f.φ (c.φ x) := fun c =>
      congrArg (fun y => f.φ (c.φ y)) (f.φ.symm_apply_apply x)
    exact f.φ.injective (((h3 _).symm.trans h1).trans (h2.symm.trans (h3 _)))
  obtain ⟨⟨φ, _, _, _⟩, _⟩ := a
  obtain ⟨⟨φ', _, _, _⟩, _⟩ := b
  have : φ = φ' := Diffeomorph.ext h'
  subst this
  rfl

/-- **Two solutions with the same three different marked values are isomorphic.** -/
theorem _root_.GWMemoir.P1soSol.nonempty_iso (hk : 3 ≤ k) (hα : P1soSol α) (hβ : P1soSol β) (hi : Injective fun i => α.u (α.dom.marked i))
    (h : ∀ i, α.u (α.dom.marked i) = β.u (β.dom.marked i)) : Nonempty (StableMap.Iso α β) := by
  obtain ⟨p, hp⟩ := hα.exists_smNF hk hi
  obtain ⟨p', hp'⟩ := hβ.exists_smNF hk (by rwa [← funext h])
  exact p1cls_iso_of_nf (Or.inl ⟨p, hp⟩) (Or.inl ⟨p', hp'⟩) (triple_eq h)

/-- Being a solution is invariant under isomorphisms. -/
theorem _root_.GWMemoir.P1soSol.of_iso (hk : 3 ≤ k) (f : StableMap.Iso α β) (h : P1soSol β) : P1soSol α :=
  (p1so_nf_iff_of_unif p1ua_unif hk).2
    (((p1so_nf_iff_of_unif p1ua_unif hk).1 h).imp (P1ClsNF.of_iso f) (P1ClsDNF.of_iso f))

/-- **The Möbius maps have genus `0` and the class `[id]`.** -/
theorem hasInvariants_mobius (h0 : 0 < δ) (h1 : δ < 2 * Real.pi) (p : p1Conf3) : HasInvariants h0 h1 0 sphereClass (p1MobStableMap p δ) :=
  ⟨arithGenus_sphere3, homologyClass_comp_iso (X := sphere3) (Y := sphere3) (p1MAutDiffeo (p1MobAut p))
    (fun x w => ((p1MobAut p).holo x w).symm) (punctAdm_id (X := sphere3)) (StableMap.punctAdm le_rfl h0 h1.le (p1MobStableMap p δ))
    fun _ => rfl⟩

/-- Three different points as a point of the configuration space. -/
def confOfInjective {w : Fin 3 → S2} (hw : Injective w) : p1Conf3 :=
  ⟨(w 0, w 1, w 2), hw.ne (by decide), hw.ne (by decide), hw.ne (by decide)⟩

lemma p1Pt_confOfInjective {w : Fin 3 → S2} (hw : Injective w) : p1Pt (confOfInjective hw) = w := by
  funext i; fin_cases i <;> rfl

end Maps

/-! ## 2. The solution set -/

section Isotropy

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q]
  {om : SymplecticForm E Q} {δ : ℕ → ℝ}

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

variable {m : ℕ} {J : AlmostComplexStructure E Q} [Nontrivial E] (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)

/-- The stable map which belongs to an object of the model. -/
abbrev modelStableMap (x : (typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).Obj) : StableMap om m 3 (δ 0) :=
  (typeLabel om m δ D.metrizable_natTop).obj ((typeConstruction D.metrizable_natTop h0 h1 g c).modelObjMap
    (typeCover h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).base.Ψ x)

/-- **The isotropy group of an object of the model is trivial** if the stable map has no automorphisms except the identity. -/
theorem subsingleton_isotropy_of_subsingleton_iso
    (x : (typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).S.A.Obj)
    (h : Subsingleton (StableMap.Iso (modelStableMap h0 h1 g c D A hcov x) (modelStableMap h0 h1 g c D A hcov x))) :
    Subsingleton ((typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).S.A.X.Isotropy x) := by
  let F := (typeConstruction D.metrizable_natTop h0 h1 g c).modelFunctor
    ((ofProposition_3_39 (typeBundleUniformizers h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A))
      (type_proposition_3_39 h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A))).modelBase
        (typeCover h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).Ψ)
  have h' : Subsingleton ((typeGCT D.metrizable_natTop h0 h1 g c).toGroupoidStr.Isotropy (F.obj x)) :=
    ⟨fun f f' => GroupoidStr.Isotropy.ext (Subtype.ext (mor_eq_of_subsingleton
      (x := (show typeObj om m h0 h1 g c from F.obj x).1) (y := (show typeObj om m h0 h1 g c from F.obj x).1) h
      (congrArg Subtype.val f.src_val) (congrArg Subtype.val f.tgt_val)
      (congrArg Subtype.val f'.src_val) (congrArg Subtype.val f'.tgt_val)))⟩
  exact subsingleton_isotropy_of_modelFunctor _ _ h'

end Isotropy

section Solutions

variable {δ : ℕ → ℝ} (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (D : PolyfoldData (goodUniformizers omS2 3 δ) (goodCS omS2 3 δ))

/-- **The Möbius map `M_p` on `S²` with the marked points `e₀, e₁, e₂`**, as an object over `Z`. -/
def mobiusObj (p : p1Conf3) : (typeGCT D.metrizable_natTop h0 h1 0 sphereClass).Obj :=
  (⟨(p1MobStableMap p (δ 0), none), hasInvariants_mobius h0 h1 p⟩ : typeObj omS2 3 h0 h1 0 sphereClass)

/-- **The class `[S², e₀, e₁, e₂, M_p]`** in `Z`. -/
def mobiusClass (p : p1Conf3) : (typeGCT D.metrizable_natTop h0 h1 0 sphereClass).toGroupoidStr.OrbitSpace :=
  (typeGCT D.metrizable_natTop h0 h1 0 sphereClass).toGroupoidStr.π (mobiusObj h0 h1 D p)

variable {κ : Type} (A : κ → LiftedChart omS2 3 δ jStd)
  (hcov : ∀ γ : StableMap omS2 3 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)

/-- **The classes of the Möbius maps are solutions.** -/
theorem mobiusClass_mem_solutionSet (p : p1Conf3) :
    mobiusClass h0 h1 D p ∈ (gwSection h0 h1 0 sphereClass D A hcov hest).1.solutionSet := by
  rw [show (gwSection h0 h1 0 sphereClass D A hcov hest).1.solutionSet = _ from
    solutionSet_typeCRSection h0 h1 0 sphereClass D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest]
  refine ⟨mobiusObj h0 h1 D p, ?_, rfl⟩
  funext z
  exact (stableCR_eq_dbar (p1MobStableMap p (δ 0)) (z := z) fun hz => by
    obtain ⟨q, hq, -⟩ := hz
    exact hq).trans ((p1so_sol_mob p (δ 0)).1.holo z)

/-- **`ev_i([S², e₀, e₁, e₂, M_p]) = p_i`.** -/
theorem typeEv_mobiusClass (p : p1Conf3) :
    ((typeEv h0 h1 0 sphereClass D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).toFun (mobiusClass h0 h1 D p)).down = p1Pt p :=
  funext fun i => p1Mob_eval p i

/-- **The stable maps over the solution set are solutions** in the sense of the classification. -/
theorem p1soSol_of_mem_solutionSet {a : (typeGCT D.metrizable_natTop h0 h1 0 sphereClass).Obj}
    (ha : (typeGCT D.metrizable_natTop h0 h1 0 sphereClass).toGroupoidStr.π a ∈ (gwSection h0 h1 0 sphereClass D A hcov hest).1.solutionSet) :
    P1soSol ((typeLabel omS2 3 δ D.metrizable_natTop).obj a) := by
  rw [show (gwSection h0 h1 0 sphereClass D A hcov hest).1.solutionSet = _ from
    solutionSet_typeCRSection h0 h1 0 sphereClass D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest] at ha
  obtain ⟨b, hb, e⟩ := ha
  obtain ⟨f⟩ := (type_π_eq_iff a b).1 e.symm
  have hi : HasInvariants h0 h1 0 sphereClass ((typeLabel omS2 3 δ D.metrizable_natTop).obj b) :=
    (show typeObj omS2 3 h0 h1 0 sphereClass from b).2
  exact (p1soSol_of_hasInvariants h0 h1 ((stableCR_eq_zero_iff_isJHolMap isCompatible_jStd le_rfl h0 h1).1 hb).isHolomorphic hi).of_iso le_rfl f

/-- **The solutions with three different marked values have no nodes.** -/
theorem nodes_eq_empty_of_mem_solutionSet {a : (typeGCT D.metrizable_natTop h0 h1 0 sphereClass).Obj}
    (ha : (typeGCT D.metrizable_natTop h0 h1 0 sphereClass).toGroupoidStr.π a ∈ (gwSection h0 h1 0 sphereClass D A hcov hest).1.solutionSet)
    (hi : Injective (evObj (typeLabel omS2 3 δ D.metrizable_natTop) a)) :
    ((typeLabel omS2 3 δ D.metrizable_natTop).obj a).dom.nodes = ∅ :=
  (p1soSol_of_mem_solutionSet h0 h1 D A hcov hest ha).nodes_eq_empty le_rfl hi

/-- The model of the polyfold `Z` on which the section `∂̄` is represented. -/
abbrev sphereModel := (typeCRRep h0 h1 0 sphereClass D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).S

/-- The points of the model which belong to solutions. -/
abbrev IsModelSolution (y : (sphereModel h0 h1 D A hcov hest).A.Obj) : Prop :=
  (sphereModel h0 h1 D A hcov hest).γ ((sphereModel h0 h1 D A hcov hest).A.X.π y) ∈ (gwSection h0 h1 0 sphereClass D A hcov hest).1.solutionSet

/-- The stable map of an object of the model over the solution set is a solution. -/
theorem p1soSol_modelStableMap {y : (sphereModel h0 h1 D A hcov hest).A.Obj} (hy : IsModelSolution h0 h1 D A hcov hest y) :
    P1soSol (modelStableMap h0 h1 0 sphereClass D A hcov y) :=
  p1soSol_of_mem_solutionSet h0 h1 D A hcov hest hy

/-- **The surface has no nodes at the solutions of the model with three different marked values.** -/
theorem nodes_modelStableMap_eq_empty {y : (sphereModel h0 h1 D A hcov hest).A.Obj} (hy : IsModelSolution h0 h1 D A hcov hest y)
    (hi : Injective (typeModelEv h0 h1 0 sphereClass D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) y)) : (modelStableMap h0 h1 0 sphereClass D A hcov y).dom.nodes = ∅ :=
  (p1soSol_modelStableMap h0 h1 D A hcov hest hy).nodes_eq_empty le_rfl hi

/-- **The isotropy groups are trivial** at the solutions with three different marked values. -/
theorem subsingleton_isotropy_of_injective_ev (y : (sphereModel h0 h1 D A hcov hest).A.Obj)
    (hy : IsModelSolution h0 h1 D A hcov hest y) (hi : Injective (typeModelEv h0 h1 0 sphereClass D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) y)) :
    Subsingleton ((sphereModel h0 h1 D A hcov hest).A.X.Isotropy y) :=
  subsingleton_isotropy_of_subsingleton_iso h0 h1 0 sphereClass D A hcov hest y
    ((p1soSol_modelStableMap h0 h1 D A hcov hest hy).subsingleton_aut le_rfl hi)

/-- **`ev` is injective on the classes of the solutions with three different marked values.** -/
theorem γ_eq_of_modelEv_eq (y y' : (sphereModel h0 h1 D A hcov hest).A.Obj)
    (hy : IsModelSolution h0 h1 D A hcov hest y)
    (hy' : IsModelSolution h0 h1 D A hcov hest y') (hi : Injective (typeModelEv h0 h1 0 sphereClass D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) y)) (e : typeModelEv h0 h1 0 sphereClass D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) y = typeModelEv h0 h1 0 sphereClass D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) y') :
    (sphereModel h0 h1 D A hcov hest).γ ((sphereModel h0 h1 D A hcov hest).A.X.π y) = (sphereModel h0 h1 D A hcov hest).γ ((sphereModel h0 h1 D A hcov hest).A.X.π y') :=
  (type_π_eq_iff _ _).2 ((p1soSol_modelStableMap h0 h1 D A hcov hest hy).nonempty_iso le_rfl
    (p1soSol_modelStableMap h0 h1 D A hcov hest hy') hi (congrFun e))

set_option maxHeartbeats 1600000 in -- the polyfold structure is unfolded
/-- **Every triple of different points is the value of `ev` at a solution.** -/
theorem exists_solution_modelEv_eq {w : Fin 3 → S2} (hw : Injective w) :
    ∃ y : (sphereModel h0 h1 D A hcov hest).A.Obj, IsModelSolution h0 h1 D A hcov hest y ∧ typeModelEv h0 h1 0 sphereClass D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) y = w := by
  obtain ⟨x, hx⟩ := (sphereModel h0 h1 D A hcov hest).γ.surjective (mobiusClass h0 h1 D (confOfInjective hw))
  obtain ⟨y, rfl⟩ := Quotient.exists_rep x
  have hx' : (sphereModel h0 h1 D A hcov hest).γ ((sphereModel h0 h1 D A hcov hest).A.X.π y) = mobiusClass h0 h1 D (confOfInjective hw) := hx
  have hm : IsModelSolution h0 h1 D A hcov hest y := by
    unfold IsModelSolution; rw [hx']; exact mobiusClass_mem_solutionSet h0 h1 D A hcov hest _
  refine ⟨y, hm, ?_⟩
  have h2 := typeEv_mobiusClass h0 h1 D A hcov (confOfInjective hw)
  rw [← hx', p1Pt_confOfInjective] at h2
  exact h2

end Solutions

/-! ## 3. Products of disjoint open sets -/

/-- The product `U₀ × U₁ × U₂ ⊆ (S²)³`. -/
def sphereBox (U : Fin 3 → Set S2) : Set (Fin 3 → S2) := {w | ∀ i, w i ∈ U i}

lemma isOpen_sphereBox {U : Fin 3 → Set S2} (hU : ∀ i, IsOpen (U i)) : IsOpen (sphereBox U) := by
  rw [sphereBox, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => (hU i).preimage (continuous_apply i)

lemma isClosed_sphereBox {K : Fin 3 → Set S2} (hK : ∀ i, IsClosed (K i)) : IsClosed (sphereBox K) := by
  rw [sphereBox, ofPred_forall]
  exact isClosed_iInter fun i => (hK i).preimage (continuous_apply i)

lemma sphereBox_mono {K U : Fin 3 → Set S2} (h : ∀ i, K i ⊆ U i) : sphereBox K ⊆ sphereBox U := fun _ hw i => h i (hw i)

/-- The points of `U₀ × U₁ × U₂` have different components, if the sets are pairwise disjoint. -/
lemma injective_of_mem_sphereBox {U : Fin 3 → Set S2} (hd : Pairwise fun i j => Disjoint (U i) (U j)) {w : Fin 3 → S2} (hw : w ∈ sphereBox U) :
    Injective w := fun i j h => by
  by_contra hij
  exact disjoint_left.1 (hd hij) (hw i) (h ▸ hw j)

/-- `pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃` vanishes outside `K₀ × K₁ × K₂` if `α_i` vanishes outside `K_i`. -/
theorem sphereProductForm_eq_zero_of_notMem {α : Fin 3 → smoothForms 𝓘(ℝ, E2) S2 2} {K : Fin 3 → Set S2}
    (h0 : ∀ i, ∀ x ∉ K i, valueAt (α i).1 x = 0) : ∀ w ∉ sphereBox K, valueAt (sphereProductForm α).1 w = 0 := fun w hw => by
  obtain ⟨i, hi⟩ := not_forall.1 hw
  exact sphereProductForm_eq_zero α i (h0 i _ hi)

/-! ## 4. The product form on the model -/

section PullbackValue

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Type 1} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ M)
  {Z : Type 1} [TopologicalSpace Z] (p : PolyfoldStructure Z) {φ : p.X.Obj → X}
  (hφ : p.X.X.PObj.IsScSmoothMap (manifoldMPolyfold I M h) φ) (hinv : ∀ ψ : p.X.Mor, φ (p.X.X.src ψ) = φ (p.X.X.tgt ψ)) {G : Z → X}
  (hG : ∀ x, G (p.β (p.X.X.π x)) = φ x) {c : PolyfoldClass Z} (hp : (⟦p⟧ : PolyfoldClass Z) = c)

set_option maxHeartbeats 1600000 in -- the structures of the manifolds are unfolded
/-- **The value of `ev^*τ` on vectors tangent to a submanifold**: it is `τ(ev(y))(T ev(v₁), …, T ev(v_n))`. -/
theorem modelFormValue_pullback {n : ℕ} (hn0 : 0 < n) (τ : smoothForms I M n) {N : Set p.X.Obj} (hN : p.X.X.PObj.IsSmoothSubmanifold N)
    {y : p.X.Obj} (hy : y ∈ N) {v : Fin n → p.X.X.PObj.TangentSpace} (hv : ∀ j, v j ∈ p.X.X.PObj.submanifoldTangent N y) :
    modelFormValue p hp (ScMap.pullback (toTrivialScMap p (manifoldMPolyfold I M h) hφ hinv hG hp) n (toScFormₗ h n τ)) v =
      valueAt τ.1 (h (φ y)) fun j => imageVec h hφ (v j) := by
  have e1 := (toStructure_pullback_toTrivialScMap p (manifoldMPolyfold I M h) hφ hinv hG hp n
    ((manifoldStructure I M h).X.epFormsInftyOf n 0 ⟨formFamily h τ.1, formFamily_mem_epForms h τ.2⟩)).trans (EP.epFormsInftyPullback_of _ _ _ _)
  refine (congrArg (fun θ => (p.X.epFormsInftyEval n).ev θ v) e1).trans ?_
  have hx : ∀ j, v j ∈ p.X.X.PObj.tangentFiber (p.X.X.PObj.tangentProj (v ⟨0, hn0⟩)) := fun j =>
    MPolyfold.level_ext ((hv j).1.trans (hv ⟨0, hn0⟩).1.symm)
  refine (p.X.epFormsInftyEval_of_zero _ _ hN hy hv).trans ((dif_pos hn0).trans ((dif_pos hx).trans ?_))
  have hxy : p.X.X.PObj.levelVal 1 (p.X.X.PObj.tangentProj (v ⟨0, hn0⟩)) = y := (hv ⟨0, hn0⟩).1
  have hvec : (fun j => imageLin h hφ (p.X.X.PObj.tangentProj (v ⟨0, hn0⟩)) ⟨v j, hx j⟩) = fun j => imageVec h hφ (v j) :=
    funext fun j => imageLin_apply h _ _
  change valueAt τ.1 (h (φ (p.X.X.PObj.levelVal 1 _))) (fun j => imageLin h hφ _ ⟨v j, hx j⟩) = _
  rw [hvec, hxy]

end PullbackValue

/-- **The product of the sc-forms `pr_i^*α_i` is the sc-form of `pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃`.** -/
theorem powProductForm_sphere {X : Type 1} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ (Fin 3 → S2))
    {Y : Type 1} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] (h' : Y ≃ₜ S2) (α : Fin 3 → smoothForms 𝓘(ℝ, E2) S2 2) :
    powProductForm h h' (d := fun _ => 2) 6 α = toScFormₗ h 6 (sphereProductForm α) := by
  refine DirectSum.of_injective (β := fun n => ScForm (manifoldClass (powModel E2 3) (Fin 3 → S2) h) n) 6 ?_
  refine (ofForm_powProductForm h h' (by simp) α).trans ?_
  have e : toScFormₗ h 6 (sphereProductForm α) = scWedge (manifoldClass (powModel E2 3) (Fin 3 → S2) h) (2 + 2) 2
      (scWedge _ 2 2 (toScFormₗ h 2 (projectionForm 0 (α 0))) (toScFormₗ h 2 (projectionForm 1 (α 1)))) (toScFormₗ h 2 (projectionForm 2 (α 2))) :=
    (toScFormₗ_smoothWedge h _ _).trans (congrArg (fun a => scWedge _ (2 + 2) 2 a _) (toScFormₗ_smoothWedge h _ _))
  rw [e]
  refine Eq.trans ?_ ((congrArg (· * ofForm _ 2 (toScFormₗ h 2 (projectionForm 2 (α 2)))) (ofForm_mul_ofForm (toScFormₗ h 2 (projectionForm 0 (α 0)))
    (toScFormₗ h 2 (projectionForm 1 (α 1))))).trans (ofForm_mul_ofForm _ _))
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  rfl

section ProductValue

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {m : ℕ}
  {X : Type 1} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ (Fin m → M))
  {Y : Type 1} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] (h' : Y ≃ₜ M)
  {Z : Type 1} [TopologicalSpace Z] (p : PolyfoldStructure Z) {φ : p.X.Obj → X}
  (hφ : p.X.X.PObj.IsScSmoothMap (manifoldMPolyfold (ModelWithCorners.pi fun _ : Fin m => I) (Fin m → M) h) φ)
  (hinv : ∀ ψ : p.X.Mor, φ (p.X.X.src ψ) = φ (p.X.X.tgt ψ)) {G : Z → X}
  (hG : ∀ x, G (p.β (p.X.X.π x)) = φ x) {c : PolyfoldClass Z} (hp : (⟦p⟧ : PolyfoldClass Z) = c)

set_option maxHeartbeats 1600000 in -- the structures of the manifolds are unfolded
/-- **The value of `ev₁^*α₁ ∧ … ∧ ev_m^*α_m` on vectors tangent to a submanifold**, for a map `ev : Z → M^m`: it is
`τ(ev(y))(T ev(v₁), …, T ev(v_n))` for the form `τ = pr₁^*α₁ ∧ … ∧ pr_m^*α_m` on `M^m`. -/
theorem modelFormValue_productForm {n : ℕ} (hn0 : 0 < n) {d : Fin m → ℕ} (α : ∀ i, smoothForms I M (d i))
    (τ : smoothForms (ModelWithCorners.pi fun _ : Fin m => I) (Fin m → M) n) (hτ : powProductForm h h' n α = toScFormₗ h n τ)
    {N : Set p.X.Obj} (hN : p.X.X.PObj.IsSmoothSubmanifold N) {y : p.X.Obj} (hy : y ∈ N)
    {v : Fin n → p.X.X.PObj.TangentSpace} (hv : ∀ j, v j ∈ p.X.X.PObj.submanifoldTangent N y) :
    modelFormValue p hp (productForm (componentMap h h'
        (toTrivialScMap p (manifoldMPolyfold (ModelWithCorners.pi fun _ : Fin m => I) (Fin m → M) h) hφ hinv hG hp)) n
        fun i => toScFormₗ h' (d i) (α i)) v =
      valueAt τ.1 (h (φ y)) fun j => imageVec h hφ (v j) :=
  (congrArg (fun θ => modelFormValue p hp θ v) ((pullback_powProductForm h h' _ n α).symm.trans (congrArg _ hτ))).trans
    (modelFormValue_pullback h p hφ hinv hG hp hn0 τ hN hy hv)

end ProductValue

section EvaluationValue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] [Nontrivial E]
  {om : SymplecticForm E Q} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}
  {m : ℕ} (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
  (g : ℤ) (h3 : 3 ≤ 2 * g + m) (c : Module.Dual ℝ (DeRhamH2 E Q)) (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ))
  {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)

set_option maxHeartbeats 1600000 in -- the polyfold structure is unfolded
/-- **The value of `γ^*1 ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` on the model**, for every genus and every class: it is the value of `ev^*τ` for the form
`τ = pr₁^*α₁ ∧ … ∧ pr_m^*α_m` on `Q^m`. -/
theorem modelFormValue_gwGammaProduct {n : ℕ} (hn0 : 0 < n) {d : Fin m → ℕ} (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i))
    (τ : smoothForms (powModel E m) (Fin m → Q) n)
    (hτ : powProductForm Homeomorph.ulift.{1} Homeomorph.ulift.{1} n (fun i => (α i).1) = toScFormₗ Homeomorph.ulift.{1} n τ)
    {S : Set (evaluationStructure h0 h1 g c D A hcov hest).X.Obj} (hS : (evaluationStructure h0 h1 g c D A hcov hest).X.X.PObj.IsSmoothSubmanifold S)
    {y : (evaluationStructure h0 h1 g c D A hcov hest).X.Obj} (hy : y ∈ S)
    {v : Fin n → (evaluationStructure h0 h1 g c D A hcov hest).X.X.PObj.TangentSpace}
    (hv : ∀ j, v j ∈ (evaluationStructure h0 h1 g c D A hcov hest).X.X.PObj.submanifoldTangent S y) :
    modelFormValue (evaluationStructure h0 h1 g c D A hcov hest) (evaluationStructure_mem h0 h1 g c D A hcov hest)
        (gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov n (closedOne _) α) v =
      valueAt τ.1 (Homeomorph.ulift.{1} (ULift.up (typeModelEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) y))) fun j =>
        imageVec Homeomorph.ulift.{1} (isScSmoothMap_modelEvaluation h0 h1 g c D A hcov) (v j) := by
  have e : gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov n (closedOne _) α = _ := gwGammaProduct_one h0 h1 hmono hlt g h3 c D A hcov n α
  refine (congrArg (fun θ => modelFormValue (evaluationStructure h0 h1 g c D A hcov hest)
    (evaluationStructure_mem h0 h1 g c D A hcov hest) θ v) e).trans ?_
  exact modelFormValue_productForm (I := 𝓘(ℝ, E)) Homeomorph.ulift.{1} Homeomorph.ulift.{1} (evaluationStructure h0 h1 g c D A hcov hest)
    (isScSmoothMap_modelEvaluation h0 h1 g c D A hcov) _ _ _ hn0 (fun i => (α i).1) τ hτ hS hy hv

set_option maxHeartbeats 3200000 in -- the section and its orientation are unfolded
/-- **`∫_{(S(∂̄_J), ϑ)} γ^*1 ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m = ∫_{Q^m} τ`** for the solution set with the multisection `λ = 0`, where
`τ = pr₁^*α₁ ∧ … ∧ pr_m^*α_m` vanishes outside a closed subset of the open set `V₀`: the isotropy groups at the solutions over `V₀` are trivial, and
`ev` maps their classes bijectively onto `V₀` and preserves the orientation. -/
theorem integral_gwGammaProduct_of_isOpen (hJ : IsCompatible om J) (hA : CoversSmoothPart hJ.isTame A) {k : ℕ}
    (M : ModelSolutionSet (gwOrientation hJ h0 h1 g c D A hcov hest hA).a k)
    (hΛ : M.Λ = zeroMultisection (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.S.A)
    (hc : IsCanonicalFor M.Λ (gwOrientation hJ h0 h1 g c D A hcov hest hA).hF.2 (gwOrientation hJ h0 h1 g c D A hcov hest hA).hsec
      (gwOrientation hJ h0 h1 g c D A hcov hest hA).o (k + 1) M.T)
    {d : Fin m → ℕ} (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) (τ : smoothForms (powModel E m) (Fin m → Q) (k + 1))
    (hτ : powProductForm Homeomorph.ulift.{1} Homeomorph.ulift.{1} (k + 1) (fun i => (α i).1) = toScFormₗ Homeomorph.ulift.{1} (k + 1) τ)
    {V₀ K₀ : Set (Fin m → Q)} (hV₀ : IsOpen V₀) (hK₀ : IsClosed K₀) (hKV : K₀ ⊆ V₀) (hτ0 : ∀ w ∉ K₀, valueAt τ.1 w = 0)
    (hiso : ∀ y : (typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).S.A.Obj,
      (typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).S.γ
        ((typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).S.A.X.π y) ∈
          (gwSection h0 h1 g c D A hcov hest).1.solutionSet →
      typeModelEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) y ∈ V₀ →
      Subsingleton ((typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).S.A.X.Isotropy y))
    (hinj : ∀ y y' : (typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).S.A.Obj,
      (typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).S.γ
        ((typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).S.A.X.π y) ∈
          (gwSection h0 h1 g c D A hcov hest).1.solutionSet →
      (typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).S.γ
        ((typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).S.A.X.π y') ∈
          (gwSection h0 h1 g c D A hcov hest).1.solutionSet →
      typeModelEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) y ∈ V₀ →
      typeModelEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) y =
        typeModelEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) y' →
      (typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).S.γ
          ((typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).S.A.X.π y) =
        (typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).S.γ
          ((typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).S.A.X.π y'))
    (hsurj : ∀ w ∈ V₀, ∃ y : (typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).S.A.Obj,
      (typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).S.γ
        ((typeCRRep h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest).S.A.X.π y) ∈
          (gwSection h0 h1 g c D A hcov hest).1.solutionSet ∧
      typeModelEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) y = w)
    (b : Basis (Fin (k + 1)) ℝ (Fin m → E)) {ω₀ : TangentOrientation (powModel E m) (Fin m → Q) (k + 1)}
    {τ₀ : ManifoldForm (powModel E m) (Fin m → Q) (k + 1)} (hω₀ : OrientedByForm ω₀ τ₀)
    (hor : ∀ (x : (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.S.A.Obj)
      (K : KernelBranching (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.S.A (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.F
        (zeroMultisection (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.S.A) x) (i : K.ι)
      (y : (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.S.A.Obj), y ∈ K.M i →
      (gwOrientation hJ h0 h1 g c D A hcov hest hA).a.S.γ ((gwOrientation hJ h0 h1 g c D A hcov hest hA).a.S.A.X.π y) ∈
        (gwSection h0 h1 g c D A hcov hest).1.solutionSet →
      typeModelEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) y ∈ V₀ →
      ∀ v : Fin (k + 1) → (typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).X.PObj.TangentSpace,
        (∀ j, v j ∈ (typeModel h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)).X.PObj.submanifoldTangent (K.M i) y) →
        ((K.orTangent (gwOrientation hJ h0 h1 g c D A hcov hest hA).hF.2 (gwOrientation hJ h0 h1 g c D A hcov hest hA).hsec
          (gwOrientation hJ h0 h1 g c D A hcov hest hA).o i y).IsPos v ↔
            IsPositiveBasis (tangentOrToModel (ω₀ (typeModelEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) y))) fun j =>
              imageVec Homeomorph.ulift.{1} (isScSmoothMap_modelEvaluation h0 h1 g c D A hcov) (v j))) :
    (M.toOrientedPerturbation (gwOrientation hJ h0 h1 g c D A hcov hest hA).ha).integral
        (gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov (k + 1) (closedOne _) α) = orientedIntegral b ω₀ τ.1 := by
  refine integral_eq_orientedIntegral_of_isOpen (gwOrientation hJ h0 h1 g c D A hcov hest hA) M hΛ Homeomorph.ulift.{1}
    (gwOrientation hJ h0 h1 g c D A hcov hest hA).ha hc (isScSmoothMap_modelEvaluation h0 h1 g c D A hcov)
    (fun φ => congrArg ULift.up (modelEvaluation_src_eq_tgt h0 h1 g c D A hcov φ)) hV₀ hK₀ hKV (fun y hy hyV => hiso y hy hyV)
    (fun y y' hy hy' hyV e => hinj y y' hy hy' hyV (congrArg ULift.down e)) (fun q hq => ?_) b hω₀ τ.2 hτ0 _
    (fun S hS _ y hy _ v hv => modelFormValue_gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov hest (Nat.succ_pos k) α τ hτ hS hy hv)
    (fun S hS _ y hy hyV v hv => ?_) fun x K i y hyK hy hyV v hv => hor x K i y hyK hy hyV v hv
  · obtain ⟨y, hy, e⟩ := hsurj _ hq
    exact ⟨y, hy, congrArg ULift.up e⟩
  · exact (modelFormValue_gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov hest (Nat.succ_pos k) α τ hτ hS hy hv).trans
      (DFunLike.congr_fun (hτ0 _ fun h => hyV (hKV h)) _)

end EvaluationValue

section Value

variable {δ : ℕ → ℝ} (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
  (h3 : 3 ≤ 2 * (0 : ℤ) + (3 : ℕ)) (D : PolyfoldData (goodUniformizers omS2 3 δ) (goodCS omS2 3 δ))
  {κ : Type} (A : κ → LiftedChart omS2 3 δ jStd)
  (hcov : ∀ γ : StableMap omS2 3 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)

/-- **On the model `γ^*1 ∧ ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃ = ev^*(pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃)`**, on the tangent spaces of every submanifold. -/
theorem modelFormValue_gwGammaProduct_sphere (α : Fin 3 → closedForms 𝓘(ℝ, E2) S2 2)
    {S : Set (sphereModel h0 h1 D A hcov hest).A.Obj} (hS : (sphereModel h0 h1 D A hcov hest).A.X.PObj.IsSmoothSubmanifold S)
    {y : (sphereModel h0 h1 D A hcov hest).A.Obj} (hy : y ∈ S) {v : Fin 6 → (sphereModel h0 h1 D A hcov hest).A.X.PObj.TangentSpace}
    (hv : ∀ j, v j ∈ (sphereModel h0 h1 D A hcov hest).A.X.PObj.submanifoldTangent S y) :
    modelFormValue (evaluationStructure h0 h1 0 sphereClass D A hcov hest) (evaluationStructure_mem h0 h1 0 sphereClass D A hcov hest)
        (gwGammaProduct h0 h1 hmono hlt 0 h3 sphereClass D A hcov 6 (closedOne _) (d := fun _ => 2) α) v =
      valueAt (sphereProductForm fun i => (α i).1).1
        (Homeomorph.ulift.{1} (ULift.up (typeModelEv h0 h1 0 sphereClass D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) y))) fun j =>
        imageVec Homeomorph.ulift.{1} (isScSmoothMap_modelEvaluation h0 h1 0 sphereClass D A hcov) (v j) :=
  modelFormValue_gwGammaProduct h0 h1 hmono hlt 0 h3 sphereClass D A hcov hest (by norm_num) α (sphereProductForm fun i => (α i).1)
    (powProductForm_sphere Homeomorph.ulift.{1} Homeomorph.ulift.{1} fun i => (α i).1) hS hy hv

/-- **The form vanishes on the tangent spaces at the points with `ev(y) ∉ U₀ × U₁ × U₂`**, if `α_i` vanishes outside `K_i ⊆ U_i`. -/
theorem modelFormValue_gwGammaProduct_eq_zero (α : Fin 3 → closedForms 𝓘(ℝ, E2) S2 2) {K U : Fin 3 → Set S2} (hKU : ∀ i, K i ⊆ U i)
    (hα : ∀ i, ∀ x ∉ K i, valueAt (α i).1.1 x = 0)
    {S : Set (sphereModel h0 h1 D A hcov hest).A.Obj} (hS : (sphereModel h0 h1 D A hcov hest).A.X.PObj.IsSmoothSubmanifold S)
    {y : (sphereModel h0 h1 D A hcov hest).A.Obj} (hy : y ∈ S) (hyU : typeModelEv h0 h1 0 sphereClass D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) y ∉ sphereBox U)
    {v : Fin 6 → (sphereModel h0 h1 D A hcov hest).A.X.PObj.TangentSpace}
    (hv : ∀ j, v j ∈ (sphereModel h0 h1 D A hcov hest).A.X.PObj.submanifoldTangent S y) :
    modelFormValue (evaluationStructure h0 h1 0 sphereClass D A hcov hest) (evaluationStructure_mem h0 h1 0 sphereClass D A hcov hest)
        (gwGammaProduct h0 h1 hmono hlt 0 h3 sphereClass D A hcov 6 (closedOne _) (d := fun _ => 2) α) v = 0 := by
  have h := sphereProductForm_eq_zero_of_notMem hα (Homeomorph.ulift.{1} (ULift.up
    (typeModelEv h0 h1 0 sphereClass D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) y))) fun h => hyU (sphereBox_mono hKU h)
  exact (modelFormValue_gwGammaProduct_sphere h0 h1 hmono hlt h3 D A hcov hest α hS hy hv).trans (DFunLike.congr_fun h _)

end Value

end GWMemoir.General
