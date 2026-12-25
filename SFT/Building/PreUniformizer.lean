import SFT.Building.Fullness
import SFT.Building.NamedBuildings
import GWMemoir.SaCoreShrink
import GWMemoir.General.TopologyFaithful
import Polyfold.Chapter4.Families

/-!
# The chart at a building as a uniformizer

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 9, 10 and 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1; HWZ, *Polyfold
and Fredholm Theory*, 2021, Definition 19.5.6; blueprint for the stable buildings, 9.4 and 9.5.

Let `X` be the data for a chart at a building, `O` its parameter space, `G` the group of the automorphisms of the building, and `p ↦ Ψ(p)` the gluing.

* **`ChartData.famIso`**: the isomorphism `Ψ(p) → Ψ(f ∗ p)`, `[y] ↦ [f(y)]`; `famIso_trans`, `famIso_injective`.
* `ChartData.polyfold`, **`ChartData.polyfold_isTame`**: `O` as a tame M-polyfold, `d(p) = #{m | r_m = 0}`; `smooth_smul`: `G` acts by sc-smooth maps.
* **`ChartData.functor`**: the functor `G ⋉ O → C`, `p ↦ Ψ(p)`, `(f, p) ↦ (Ψ(p) → Ψ(f ∗ p))`; `functor_injective_obj`, **`functor_faithful`**. **`functor_full_iff`**: it is full if and only if
  `X.IsFull`.
* **`ChartData.uniformizer`**: for `X.IsFull` this is a uniformizer for the category of stable buildings; `uniformizer_isCentredAt`: it is centred at `Ψ(p₀) ≅ α`.
* **`buildingUniformizers`**: the uniformizer construction of the full charts, with a condition `𝒞` on the charts; **`hasClassUniformizers`**: every isomorphism class of stable buildings over a closed
  manifold has a uniformizer. `exists_uniformizer_ellipsoid`: an example.
* **`ChartData.isTangentFaithfulAt`**, `isTangentFaithfulAt_buildingUniformizers` (9.5): an element of `G` which fixes a smooth point of `O` and acts trivially on the tangent space there is the identity. No condition on the dimension of
  `Q` is needed, since the `ℝ`-component of the map can be varied.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.MPolyfold
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

/-! ## 1. The M-polyfold of a tame retract in the next universe -/

section Lift

variable {n : ℕ} {W F : ScBanach}

/-- **The M-polyfold on `ULift O`** of a retraction which preserves the coordinates in `[0, ∞)ⁿ` is tame, and `d(p) = #{i | r_i = 0}`. -/
theorem isTame_uPoly_of_coord (R : ScRetraction (((ScBanach.const (Fin n → ℝ)).prod W).prod F) {p | ∀ i, 0 ≤ p.1.1 i}) (h : ∀ x ∈ R.U, (R x).1.1 = x.1.1) (o : R.retract) :
    (saUPolyR R.isScRetract o).IsTame ∧ ∀ x : ULift.{1} R.retract, (saUPolyR R.isScRetract o).degIndex x = (Finset.univ.filter fun i => x.down.1.1.1 i = 0).card := by
  have h1 : IsTameRetract (((ScBanach.const (Fin n → ℝ)).prod W).prod F) {p | ∀ i, 0 ≤ p.1.1 i} R.retract := ⟨R, rfl, (isTameWith_of_coord R h).isTame quadrant_assoc⟩
  have h2 : (saUPolyR R.isScRetract o).IsChart (saURetractChart R.isScRetract o) := (saUPolyR R.isScRetract o).isChart_of_mem (mem_singleton _)
  refine ⟨isTame_of_forall_exists_chart _ fun x => ⟨_, h2, mem_univ _, h1⟩, fun x => ?_⟩
  exact ((saUPolyR R.isScRetract o).degIndex_eq_chartDegIndex_of_isTameRetract h2 h1 (mem_univ x)).trans (degIndex_assoc (R.retract_subset_C x.down.2))

end Lift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace ChartData

variable {X : ChartData δ}

/-! ## 2. The isomorphisms `Ψ(p) → Ψ(f ∗ p)` -/

/-- **The isomorphism `Ψ(p) → Ψ(p')`, `[y] ↦ [f(y)]`**, for `p' = f ∗ p`. -/
theorem exists_famIso (f : X.Aut) {p p' : X.Sp 0} (hp : p ∈ X.O) (hp' : p' ∈ X.O) (e : p' = act f p) :
    ∃ Φ : Building.Iso (glued p hp) (glued p' hp'), ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), Φ.φ.φ (pr p y) = pr p' (f.φ.φ y) := by
  subst e
  exact BuildingFamily.exists_canonIso X.h₀ X.hP X.hL f (mem_glueDom hp) (goodAt hp).param X.hβ (mem_range hp) (isBuilding hp) (isBuilding hp')

/-- The isomorphism `Ψ(p) → Ψ(p')`, `[y] ↦ [f(y)]`, for `p' = f ∗ p`. -/
def famIso (f : X.Aut) {p p' : X.Sp 0} (hp : p ∈ X.O) (hp' : p' ∈ X.O) (e : p' = act f p) : Building.Iso (glued p hp) (glued p' hp') := (exists_famIso f hp hp' e).choose

theorem famIso_pr (f : X.Aut) {p p' : X.Sp 0} (hp : p ∈ X.O) (hp' : p' ∈ X.O) (e : p' = act f p) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) :
    (famIso f hp hp' e).φ.φ (pr p y) = pr p' (f.φ.φ y) := (exists_famIso f hp hp' e).choose_spec y hy

/-- An isomorphism from a glued building is determined by its values at the points `[y]`. -/
theorem iso_ext {p : X.Sp 0} (hp : p ∈ X.O) {C : Building H 3 (δ.δ 0).δ} {Φ Φ' : Building.Iso (glued p hp) C}
    (h : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), Φ.φ.φ (pr p y) = Φ'.φ.φ (pr p y)) : Φ = Φ' := by
  refine Building.Iso.ext (NodedSurface.Iso.ext fun ζ => ?_)
  obtain ⟨y, hy, rfl⟩ := exists_pr p ζ
  exact h y hy

theorem mem_dom_act (f : X.Aut) {p : X.Sp 0} (hp : p ∈ X.O) (y : (NodedSurface.sigma X.Y).S) :
    f.φ.φ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (act f p).1) ↔ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) :=
  BuildingFamily.mem_dom_smulP X.h₀ X.hP X.hL f (mem_glueDom hp) (goodAt hp).param y

theorem famIso_refl {p : X.Sp 0} (hp : p ∈ X.O) (e : p = act (Building.Iso.refl _) p) : famIso (Building.Iso.refl _) hp hp e = Building.Iso.refl _ :=
  iso_ext hp fun _ hy => famIso_pr _ hp hp e hy

/-- **The composition** of the isomorphisms for `f` and `f'` is the one for `f' ∘ f`. -/
theorem famIso_trans (f f' : X.Aut) {p p' p'' : X.Sp 0} (hp : p ∈ X.O) (hp' : p' ∈ X.O) (hp'' : p'' ∈ X.O) (e : p' = act f p) (e' : p'' = act f' p') (e'' : p'' = act (f.trans f') p) :
    (famIso f hp hp' e).trans (famIso f' hp' hp'' e') = famIso (f.trans f') hp hp'' e'' := by
  refine iso_ext hp fun y hy => ?_
  refine (congrArg (famIso f' hp' hp'' e').φ.φ (famIso_pr f hp hp' e hy)).trans ?_
  have h1 : f.φ.φ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p'.1) := by rw [e]; exact (mem_dom_act f hp y).2 hy
  exact (famIso_pr f' hp' hp'' e' h1).trans (famIso_pr (f.trans f') hp hp'' e'' hy).symm

/-- **An automorphism is determined by its isomorphism `Ψ(p) → Ψ(p')`.** -/
theorem famIso_injective {f f' : X.Aut} {p p' : X.Sp 0} (hp : p ∈ X.O) (hp' : p' ∈ X.O) (e : p' = act f p) (e' : p' = act f' p) (h : famIso f hp hp' e = famIso f' hp hp' e') : f = f' := by
  refine BuildingFamily.canon_faithful X.hP (a := gluePar p'.1) (X.𝓕.agrees_parO p') fun c y hy => ?_
  have h1 : (⟨c, y⟩ : (NodedSurface.sigma X.Y).S) ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) := MultiDisks.core_subset_dom fun x _ hx => hy (mem_union.2 ⟨x, by rwa [X.𝓕.discs] at hx⟩)
  exact (famIso_pr f hp hp' e h1).symm.trans ((congrArg (fun Φ : Building.Iso (glued p hp) (glued p' hp') => Φ.φ.φ (pr p ⟨c, y⟩)) h).trans (famIso_pr f' hp hp' e' h1))

/-! ## 3. The M-polyfold and the group -/

variable (X) in
/-- The parameter space `O` in the universe of the category. -/
abbrev Space : Type 1 := ULift.{1} X.O

variable (X) in
theorem isScRetract : IsScRetract X.Sp {p | ∀ m, 0 ≤ p.1.1 m} X.O := X.retr.isScRetract

variable (X) in
/-- **The M-polyfold `O`.** -/
abbrev polyfold : MPolyfold X.Space := saUPolyR X.isScRetract ⟨_, X.center_mem⟩

variable (X) in
/-- **`O` is tame**, and its degeneracy index is the number of the `m` with `r_m = 0`. -/
theorem polyfold_isTame : X.polyfold.IsTame ∧ ∀ x : X.Space, X.polyfold.degIndex x = (Finset.univ.filter fun m => x.down.1.1.1 m = 0).card :=
  isTame_uPoly_of_coord X.retr (fun _ _ => rfl) ⟨_, X.center_mem⟩

/-- The group `G` in the universe of the category. -/
def Grp (X : ChartData δ) : Type 1 := ULift.{1} X.Aut

/-- The product `f g` is `f ∘ g`. -/
instance : Group X.Grp where
  mul f g := ULift.up (g.down.trans f.down)
  one := ULift.up (Building.Iso.refl _)
  inv f := ULift.up f.down.symm
  mul_assoc f g h := rfl
  one_mul f := ULift.ext _ _ (Building.Iso.ext (by ext x; rfl))
  mul_one f := ULift.ext _ _ (Building.Iso.ext (by ext x; rfl))
  inv_mul_cancel f := ULift.ext _ _ (Building.Iso.ext (by ext x; exact NodedSurface.Iso.symm_φ_apply f.down.φ x))

instance : Finite X.Grp := by
  have : Finite X.Aut := (bld X.hB).finite_aut le_rfl (fun o => ((δ.δ 0).pos o).le) (δ.δ 0).lt
  exact inferInstanceAs (Finite (ULift.{1} X.Aut))
instance : TopologicalSpace X.Grp := ⊥
instance : DiscreteTopology X.Grp := ⟨rfl⟩

/-- The action `f ∗ p`. -/
instance : MulAction X.Grp X.Space where
  smul f x := ULift.up ⟨act f.down x.down.1, act_mem f.down x.down.2⟩
  one_smul x := ULift.ext _ _ (Subtype.ext (act_refl x.down.1))
  mul_smul f g x := ULift.ext _ _ (Subtype.ext (act_trans g.down f.down x.down.1))

theorem smul_val (f : X.Grp) (x : X.Space) : (f • x).down.1 = act f.down x.down.1 := rfl

/-- **`G` acts by sc-smooth maps.** -/
theorem smooth_smul (f : X.Grp) : X.polyfold.IsScSmoothMap X.polyfold fun x => f • x :=
  saC_isScSmoothOn_retract X.isScRetract ⟨_, X.center_mem⟩ X.isScRetract ⟨_, X.center_mem⟩ isOpen_univ (isScDomain_univ X.Sp) (isScSmooth_act f.down) (fun _ _ => trivial) fun _ _ => rfl

end ChartData

/-! ## 4. The functor -/

variable (δ) in
/-- **The names of the objects**: `none`, or a parameter of a chart. -/
abbrev BuildingName : Type 1 := Option (Σ X : ChartData δ, X.Sp 0)

variable (δ) in
/-- **The category of the stable buildings** of class `(3, δ₀)`. -/
abbrev buildings : GroupoidalCategory.{1} := namedBuildings (H := H) (k := 3) (δ := (δ.δ 0).δ) le_rfl (fun o => ((δ.δ 0).pos o).le) (δ.δ 0).lt (BuildingName δ)

namespace ChartData

variable {X : ChartData δ}

/-- The name of the object `Ψ(p)`. -/
def name (p : X.Sp 0) : BuildingName δ := some ⟨X, p⟩

theorem name_injective : Injective (name (X := X)) := fun p p' h => by
  have h1 := Option.some.inj h
  rw [Sigma.mk.injEq] at h1
  exact eq_of_heq h1.2

/-- The object `Ψ(p)` of the category. -/
def obj (x : X.Space) : (buildings δ).Obj := (glued x.down.1 x.down.2, name x.down.1)

theorem obj_injective : Injective (obj (X := X)) := fun _ _ h => ULift.ext _ _ (Subtype.ext (name_injective (congrArg Prod.snd h)))

/-- The morphism of an isomorphism `Ψ(p) → Ψ(p')`. -/
def isoMor {x x' : X.Space} (Φ : Building.Iso (glued x.down.1 x.down.2) (glued x'.down.1 x'.down.2)) : (buildings δ).Mor := (⟨_, _, Φ⟩, name x.down.1, name x'.down.1)

theorem isoMor_injective {x x' : X.Space} : Injective (isoMor (x := x) (x' := x')) := fun Φ Φ' h => by
  have h1 := congrArg Prod.fst h
  change (⟨_, _, Φ⟩ : Σ (α : Building H 3 (δ.δ 0).δ) (β : Building H 3 (δ.δ 0).δ), Building.Iso α β) = ⟨_, _, Φ'⟩ at h1
  rw [Sigma.mk.injEq] at h1
  have h2 := eq_of_heq h1.2
  rw [Sigma.mk.injEq] at h2
  exact eq_of_heq h2.2

theorem smul_eq_iff {f : X.Grp} {x x' : X.Space} : f • x = x' ↔ x'.down.1 = act f.down x.down.1 :=
  ⟨fun h => by rw [← h]; rfl, fun h => ULift.ext _ _ (Subtype.ext h.symm)⟩

/-- The morphism `Ψ(p) → Ψ(f ∗ p)`. -/
def famMor (f : X.Grp) (x : X.Space) : (buildings δ).Mor := isoMor (x := x) (x' := f • x) (famIso f.down x.down.2 (f • x).down.2 rfl)

theorem famMor_eq (f : X.Grp) {x x' : X.Space} (h : f • x = x') : famMor f x = isoMor (x := x) (x' := x') (famIso f.down x.down.2 x'.down.2 (smul_eq_iff.1 h)) := by
  subst h; rfl

variable (X) in
/-- **The functor `G ⋉ O → C`**, `p ↦ Ψ(p)`, `(f, p) ↦ (Ψ(p) → Ψ(f ∗ p))`. -/
def functor : GroupoidFunctor (GroupoidStr.translation X.Grp X.Space) (buildings δ).toGroupoidStr where
  obj := obj
  mor p := famMor p.1 p.2
  src_mor _ := rfl
  tgt_mor _ := rfl
  mor_comp := by
    rintro ⟨f, x⟩ ⟨g, y⟩ (e : x = g • y)
    subst e
    refine (famMor_eq (f * g) (mul_smul f g y)).trans ?_
    refine Eq.trans ?_ (BldMor.comp_mk _ _ _ _ _ _).symm
    refine congrArg (isoMor (x := y) (x' := f • g • y)) ?_
    exact (famIso_trans g.down f.down _ _ _ rfl rfl _).symm
  mor_unit x := by
    refine (famMor_eq (1 : X.Grp) (one_smul _ x)).trans ?_
    exact congrArg (isoMor (x := x) (x' := x)) (famIso_refl x.down.2 _)

theorem functor_injective_obj : Injective X.functor.obj := obj_injective

/-- **The functor is faithful** (9.4). -/
theorem functor_faithful : X.functor.toFunctor.Faithful := by
  refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs ht he => ?_
  obtain ⟨f, x⟩ := p
  obtain ⟨f', x'⟩ := p'
  change x = x' at hs
  subst hs
  have h1 : f • x = f' • x := ht
  have h2 := (famMor_eq f h1).symm.trans (he.trans (famMor_eq f' rfl))
  exact Prod.ext (ULift.ext _ _ (famIso_injective _ _ _ _ (isoMor_injective h2))) rfl

/-- **The functor is full if and only if every isomorphism `Ψ(p) → Ψ(p')` is of the form `[y] ↦ [f(y)]`.** -/
theorem functor_full_iff : X.functor.toFunctor.Full ↔ X.IsFull := by
  refine (GroupoidFunctor.full_iff _).trans ⟨fun h p p' hp hp' Φ => ?_, fun h x x' φ hs ht => ?_⟩
  · obtain ⟨⟨f, x⟩, h1, h2, h3⟩ := h (ULift.up ⟨p, hp⟩) (ULift.up ⟨p', hp'⟩) (isoMor (x := ULift.up ⟨p, hp⟩) (x' := ULift.up ⟨p', hp'⟩) Φ) rfl rfl
    change x = _ at h1
    subst h1
    have h4 := isoMor_injective ((famMor_eq f h2).symm.trans h3)
    refine ⟨f.down, smul_eq_iff.1 h2, fun y hy => ?_⟩
    rw [← h4]
    exact famIso_pr f.down hp hp' _ hy
  · obtain ⟨⟨γ, γ', F⟩, m, m'⟩ := φ
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hs
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ht
    obtain ⟨f, h1, h2⟩ := h _ _ x.down.2 x'.down.2 F
    let g : X.Grp := ULift.up f
    have h3 : g • x = x' := smul_eq_iff.2 h1
    refine ⟨(g, x), rfl, h3, (famMor_eq g h3).trans (congrArg (isoMor (x := x) (x' := x')) ?_)⟩
    exact iso_ext x.down.2 fun y hy => (famIso_pr f x.down.2 x'.down.2 h1 hy).trans (h2 y hy).symm

variable (X) in
/-- **The chart at a building as a uniformizer** (9.4), for data with `X.IsFull`. -/
def uniformizer (hX : X.IsFull) : (buildings δ).Uniformizer where
  O := X.Space
  P := X.polyfold
  G := X.Grp
  smooth_smul := smooth_smul
  functor := X.functor
  injective_obj := functor_injective_obj
  full := functor_full_iff.2 hX
  faithful := functor_faithful

@[simp] theorem uniformizer_obj (hX : X.IsFull) (x : X.Space) : (X.uniformizer hX).obj x = obj x := rfl

/-- It is a uniformizer at each of its objects. -/
theorem uniformizer_isAt (hX : X.IsFull) (x : X.Space) : (X.uniformizer hX).IsAt (obj x) := ⟨x, rfl⟩

variable (X) in
/-- The centre of `O`. -/
def centerPt : X.Space := ULift.up ⟨X.center, X.center_mem⟩

/-- **It is centred at `Ψ(p₀)`**, which is isomorphic to the building at the centre (`exists_isoCenter`). -/
theorem uniformizer_isCentredAt (hX : X.IsFull) : (X.uniformizer hX).IsCentredAt (obj X.centerPt) :=
  ⟨X.centerPt, rfl, fun f => smul_eq_iff.2 (act_center f.down).symm⟩

end ChartData

/-! ## 5. The uniformizer construction -/

variable (δ) in
/-- **The uniformizer construction of the charts at buildings**: to an object `a` belong the full charts with the property `𝒞` which have `a` as a member. For `𝒞 = fun _ => True` these are all
full charts; smaller classes of charts are given by further conditions on the parameter sets `U`. -/
def buildingUniformizers (𝒞 : ChartData δ → Prop) : (buildings δ).UniformizerConstruction where
  F a := {Ψ | Ψ.IsAt a ∧ ∃ (X : ChartData δ) (hX : X.IsFull), 𝒞 X ∧ Ψ = X.uniformizer hX}
  isAt _ _ h := h.1

/-- **Every isomorphism class of stable buildings over a closed manifold has a uniformizer**, if the condition `𝒞` holds for all sufficiently small parameter sets. -/
theorem hasClassUniformizers [CompactSpace Q] {𝒞 : ChartData δ → Prop}
    (h𝒞 : ∀ X : ChartData δ, ∃ W ∈ 𝓝 X.center, ∀ (U : Set (X.Sp 0)) (h1 : IsOpen U) (h2 : X.center ∈ U) (h3 : X.𝓕.IsInvariant X.h₀ X.hP U) (h4 : U ⊆ X.U), U ⊆ W → 𝒞 (X.withU U h1 h2 h3 h4)) :
    (buildingUniformizers δ 𝒞).HasClassUniformizers := by
  intro z
  obtain ⟨⟨α, m⟩, rfl⟩ := (buildings δ).toGroupoidStr.surjective_π z
  obtain ⟨X, -, ⟨e⟩, -⟩ := Building.exists_chartData δ α GWMemoir.Neck.isCutoff_stdCutoff
  obtain ⟨W, hW, h1⟩ := h𝒞 X
  obtain ⟨U, a1, a2, a3, a4, h2, -, h3⟩ := X.exists_isFull hW
  have h4 := h1 U a1 a2 a3 a4 h2
  generalize hX' : X.withU U a1 a2 a3 a4 = X' at h3 h4
  have e' : Nonempty (Building.Iso (bld X'.hB) α) := by subst hX'; exact ⟨e⟩
  obtain ⟨e'⟩ := e'
  obtain ⟨Φ, -⟩ := X'.exists_isoCenter
  exact ⟨ChartData.obj X'.centerPt, (namedBuildings_π_eq_iff _ _ _ _ _).2 ⟨Φ.symm.trans e'⟩, _, ChartData.uniformizer_isAt h3 X'.centerPt, X', h3, h4, rfl⟩

/-- All full charts give uniformizers at every class. -/
theorem hasClassUniformizers_full [CompactSpace Q] : (buildingUniformizers δ fun _ => True).HasClassUniformizers := hasClassUniformizers fun _ => ⟨univ, univ_mem, fun _ _ _ _ _ _ => trivial⟩

open Ellipsoid in
/-- **An example**: over the ellipsoid `S³` with an irrational parameter there is a uniformizer at a building of height two, with `d(p₀) = 1`; it contains points with `d(p) = 0`, where the glued
building has height one. -/
theorem exists_uniformizer_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (X : ChartData δ) (hX : X.IsFull), (X.uniformizer hX).IsCentredAt (ChartData.obj X.centerPt) ∧ X.polyfold.degIndex X.centerPt = 1 ∧
      ∃ x : X.Space, X.polyfold.degIndex x = 0 ∧ (ChartData.obj x).1.data.top = 0 := by
  obtain ⟨δ, X, h1, hX, p, hp, hr, h2⟩ := exists_full_chartData_ellipsoid hb hirr
  refine ⟨δ, X, hX, ChartData.uniformizer_isCentredAt hX, ?_, ULift.up ⟨p, hp⟩, ?_, h2⟩
  · have h3 : (Finset.univ.filter fun m => X.centerPt.down.1.1.1 m = 0) = Finset.univ := Finset.filter_true_of_mem fun m _ => (rfl : X.center.1.1 m = 0)
    rw [X.polyfold_isTame.2, h3, Finset.card_univ, Fintype.card_fin, h1]
  · rw [X.polyfold_isTame.2, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun m _ => (hr m).ne'

/-! ## 6. Tangent vectors of `O` -/

section Tangent

variable {F G : ScBanach}

/-- The derivative in the direction of a line. -/
theorem scDeriv_of_line {g : F 0 → G 0} (hg : IsSc1 univ g) {x h : F 1} {c : G 0} (hl : ∀ t : ℝ, g (F.toBase 1 (x + t • h)) = g (F.toBase 1 x) + t • c) :
    scDeriv univ g x (F.toBase 1 h) = c := by
  have h1 := hg.isSc1With_scDeriv.hasFDerivWithinAt x (mem_univ _)
  rw [ScBanach.lvlSet_univ, hasFDerivWithinAt_univ] at h1
  have h2 : HasDerivAt (fun t : ℝ => x + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x
  have h3 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 h2 (by simp)
  have h4 : HasDerivAt (fun t : ℝ => g (F.toBase 1 x) + t • c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const c).const_add (g (F.toBase 1 x))
  exact h3.unique (h4.congr_of_eventuallyEq (Eventually.of_forall hl))

/-- **The tangent map of a map between retracts** which is the restriction of an sc-smooth map of the ambient space. -/
theorem retractTangentMap_snd_of_ambient {C O : Set (F 0)} {f : F 0 → F 0} (hf : IsScSmooth univ f) (hO : IsScRetract F C O) (hm : MapsTo f O O) {p : F.tangent 0} (hp : p ∈ retractTangent F C O) :
    (retractTangentMap F C O f p).2 = scDeriv univ f p.1 p.2 := by
  obtain ⟨R, hR⟩ := hO
  have hf' : IsScSmoothRetractMap F C O F C O f := ⟨hm, fun R' _ => hf.comp R'.isScDomain (isScDomain_univ _) R'.isScSmooth (mapsTo_univ _ _)⟩
  have hp1 : p.1 ∈ F.lvlSet R.U 1 := by
    have h := hp
    rw [← hR, retractTangent_eq] at h
    exact R.tangent_subset h
  have hpO : p.1 ∈ F.lvlSet O 1 := retractTangent_fst_mem ⟨R, hR⟩ hp
  have hid := retractTangentMap_id ⟨R, hR⟩ (f := _root_.id) (fun _ _ => rfl) hp
  rw [retractTangentMap_eqOn (isScSmoothRetractMap_id O) R hR hp] at hid
  rw [retractTangentMap_eqOn hf' R hR hp]
  change scDeriv R.U (f ∘ R) p.1 p.2 = _
  rw [← scDeriv_comp_apply_of_isScDomain R.isScDomain (isScDomain_univ _) R.isSc1 (hf 1).1 (mapsTo_univ _ _) hp1]
  have h1 : (levelMap R 1 p.1, scDeriv R.U R p.1 p.2) = (p.1, p.2) := hid
  have h2 : levelMap R 1 p.1 = p.1 := congrArg Prod.fst h1
  have h3 : scDeriv R.U R p.1 p.2 = p.2 := congrArg Prod.snd h1
  rw [h2, h3]

end Tangent

/-! ## 7. The change of the `ℝ`-component on a small set -/

section Pert

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {𝔅 : BuildingDisks B} {L : BaseLoops B N}

/-- `(n, h₀) ↦ (n, h₀ + h)`. -/
def pert (h : ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) 0) (v : (ZSp δ hB N) 0) : (ZSp δ hB N) 0 := ZSp.mk (ZSp.par v) (ZSp.rest v + h)

variable {h : ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) 0}

theorem mapOf_pert (v : (ZSp δ hB N) 0) (y : (NodedSurface.sigma Y).S) :
    mapOf δ 𝔅 L hB (pert h v) y = mapOf δ 𝔅 L hB v y + (endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 y h := by
  rw [mapOf_eq, mapOf_eq, pert, ZSp.rest_mk, ZSp.par_mk, map_add]
  abel

/-- `τ` commutes with a change off the discs. -/
theorem tauV_pert {β : ℝ → ℝ} {hβ : IsCutoff β} (hd : ∀ q, ∀ y ∈ 𝔅.disc (pairPt (B := B) q), (endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 y h = 0) (x : (GSp δ hB N) 0) :
    tauV hβ 𝔅 L hB ((x.1, x.2.1, pert h x.2.2) : (GSp δ hB N) 0) = pert h (tauV hβ 𝔅 L hB x) := by
  have hD : EqOnDiscs 𝔅 L hB x.2.2 (pert h x.2.2) := ⟨rfl, fun q y hy => by rw [mapOf_pert, hd q y hy, add_zero]⟩
  refine Constraints.ext_mapOf (𝔅 := 𝔅) (L := L) (hD.par_tauV (x := x) rfl) fun y _ => ?_
  have h1 := hD.mapOf_tauV (hβ := hβ) (x := x) rfl y
  rw [mapOf_pert] at h1 ⊢
  exact (sub_eq_iff_eq_add.1 h1).trans (by abel)

/-- `(Id × ℛ)_*` commutes with a change of the `ℝ`-component. -/
theorem pushV_pert {R : TargetProj L} (h2 : ∀ y, ((endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 y h).2 = 0) (v : (ZSp δ hB N) 0) :
    pushV 𝔅 R hB (pert h v) = pert h (pushV 𝔅 R hB v) := by
  refine Constraints.ext_mapOf (𝔅 := 𝔅) (L := L) ((par_pushV 𝔅 R hB _).trans (par_pushV 𝔅 R hB v).symm) fun y hy => ?_
  rw [mapOf_pushV 𝔅 R hB _ hy, mapOf_pert, mapOf_pert, mapOf_pushV 𝔅 R hB _ hy]
  refine Prod.ext rfl ?_
  rw [Prod.snd_add, Prod.snd_add, h2 y, add_zero, add_zero]

/-- **`P` commutes with a change of the `ℝ`-component off the discs.** -/
theorem tgt_pert {β : ℝ → ℝ} {hβ : IsCutoff β} {R : TargetProj L} (hd : ∀ q, ∀ y ∈ 𝔅.disc (pairPt (B := B) q), (endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 y h = 0)
    (h2 : ∀ y, ((endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 y h).2 = 0) {x : (GSp δ hB N) 0} (hx : tgt hβ 𝔅 R hB x = x) :
    tgt hβ 𝔅 R hB ((x.1, x.2.1, pert h x.2.2) : (GSp δ hB N) 0) = ((x.1, x.2.1, pert h x.2.2) : (GSp δ hB N) 0) := by
  have h3 : pushG 𝔅 R hB (tau hβ 𝔅 L hB ((x.1, x.2.1, pert h x.2.2) : (GSp δ hB N) 0)) =
      ((x.1, x.2.1, pert h (pushG 𝔅 R hB (tau hβ 𝔅 L hB x)).2.2) : (GSp δ hB N) 0) :=
    congrArg (fun v => ((x.1, x.2.1, v) : (GSp δ hB N) 0)) ((congrArg (pushV 𝔅 R hB) (tauV_pert (hβ := hβ) hd x)).trans (pushV_pert h2 _))
  have h4 : tauV hβ 𝔅 L hB (pushG 𝔅 R hB (tau hβ 𝔅 L hB x)) = x.2.2 := congrArg (fun y : (GSp δ hB N) 0 => y.2.2) hx
  have h5 := tauV_pert (hβ := hβ) (L := L) hd (pushG 𝔅 R hB (tau hβ 𝔅 L hB x))
  rw [h4] at h5
  exact (congrArg (tau hβ 𝔅 L hB) h3).trans (congrArg (fun v => ((x.1, x.2.1, v) : (GSp δ hB N) 0)) h5)

/-- The levels at the anchors do not change if the change vanishes there. -/
theorem anchorLevel_pert {A : Anchors B} (hA : ∀ i, ∀ y ∈ A.Υ i, (endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 y h = 0) (v : (ZSp δ hB N) 0) :
    anchorLevel 𝔅 L hB A (pert h v) = anchorLevel 𝔅 L hB A v := by
  funext i
  exact congrArg _ (Finset.sum_congr rfl fun y hy => by rw [mapOf_pert, hA i y hy, add_zero])

/-- `κ` does not change the new map if it did not change the old one, and the change vanishes at `Υ` and `Ξ`. -/
theorem kap_pert {A : Anchors B} {R : TargetProj L} {K : Constraints (E := E) 𝔅 A L.emb R.toFun} (hA : ∀ i, ∀ y ∈ A.Υ i, (endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 y h = 0)
    (hK : ∀ z ∈ K.pts, (endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 z h = 0) {v : (ZSp δ hB N) 0} (hv : v ∈ K.dom L hB) (h1 : K.kap L hB v = v) (hv' : pert h v ∈ K.dom L hB) :
    K.kap L hB (pert h v) = pert h v := by
  refine Constraints.kap_eq_of_sat hv' fun z hz => ?_
  have h2 := Constraints.sat_kap hv z hz
  rw [h1] at h2
  rw [mapOf_pert, hK z hz, add_zero, anchorLevel_pert hA]
  exact h2

/-- **A smooth function with small support as an element of the space**, on all levels: `ζ ↦ (b(ζ), 0)` with `b(z) = 1` and `b = 0` off `W`. -/
theorem exists_bumpVec {W : Set (NodedSurface.sigma Y).S} (hW : IsOpen W) (hW' : ∀ x ∈ (endSystem δ hB).pts, x ∉ W) {z : (NodedSurface.sigma Y).S} (hz : z ∈ W) (m : ℕ) :
    ∃ (h : ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) m) (b : (NodedSurface.sigma Y).S → ℝ), b z = 1 ∧ (∀ y ∉ W, b y = 0) ∧
      ∀ y, (endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 y (((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)).toBase m h) = (b y, 0) := by
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E2)) z).mem_iff.1 (hW.mem_nhds hz)
  have h0 : ∀ y ∉ W, b y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hb h)
  have h1 : (fun y => ((b y, 0) : ℝ × RN N)) ∈ (endSystem δ hB).maps (ℝ × RN N) 3 (by norm_num) m := by
    refine EndSystem.smooth_mem_maps (b.contMDiff.prodMk_space contMDiff_const) (fun x hx => ?_) (fun x hx => ?_) fun x y hxy => ?_
    · filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds fun h => hW' x hx (hb h)] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, h0 x (hW' x hx)]
    · rw [h0 x (hW' x (Or.inl hx))]; rfl
    · have h2 : ∀ w ∈ s(x, y), b w = 0 := fun w hw => h0 w (hW' w (Or.inr ⟨_, hxy, hw⟩))
      rw [h2 x (Sym2.mem_mk_left _ _), h2 y (Sym2.mem_mk_right _ _)]
  obtain ⟨h, hh⟩ := EndSystem.exists_ev h1
  exact ⟨h, b, b.eq_one, h0, fun y => (EndSystem.ev_toBase h y).trans (hh y)⟩

end Pert

/-! ## 8. The group acts effectively on the tangent spaces -/

namespace ChartData

variable {X : ChartData δ}

/-- The space of the functions `h₀`. -/
abbrev Rest (X : ChartData δ) : ScBanach := (endSystem δ X.hB).sp (ℝ × RN X.N) 3 (by norm_num)

/-- The value `h(y)`. -/
abbrev val (X : ChartData δ) (y : (NodedSurface.sigma X.Y).S) : X.Rest 0 →L[ℝ] ℝ × RN X.N := (endSystem δ X.hB).ev (ℝ × RN X.N) (ℓ := 3) (by norm_num) 0 y

/-- The point `p + (0, 0, h, 0)`. -/
def shiftBy (h : X.Rest 0) (p : X.Sp 0) : X.Sp 0 := ((p.1.1, p.1.2.1, pert h p.1.2.2), p.2)

/-- The change of the map as an element of the space of the parameters, on every level. -/
theorem exists_vec (X : ChartData δ) (m : ℕ) (h : X.Rest m) : ∃ w : X.Sp m, ∀ (p : X.Sp 0) (t : ℝ), p + t • X.Sp.toBase m w = shiftBy (t • X.Rest.toBase m h) p := by
  let w : X.Sp m := (((0 : Fin X.B.top → ℝ), (0 : FloorNode X.B → ℂ), (((0 : NPar X.B), h) : (ZSp δ X.hB X.N) m)), (0 : X.𝓕.DefPar))
  have hw : X.Sp.toBase m w = (((0 : Fin X.B.top → ℝ), (0 : FloorNode X.B → ℂ), (ZSp.mk 0 (X.Rest.toBase m h) : (ZSp δ X.hB X.N) 0)), (0 : X.𝓕.DefPar)) := by
    refine (ScBanach.prod_toBase _ _ m w).trans (Prod.ext ?_ (map_zero _))
    refine (ScBanach.prod_toBase _ _ m w.1).trans (Prod.ext (map_zero _) ?_)
    refine (ScBanach.prod_toBase _ _ m w.1.2).trans (Prod.ext (map_zero _) ?_)
    let _ := X.hB.fintypeFree
    exact (ScBanach.prod_toBase (ScBanach.const (NPar X.B)) X.Rest m ((0 : NPar X.B), h)).trans (Prod.ext (map_zero _) rfl)
  refine ⟨w, fun p t => ?_⟩
  rw [hw]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (ZSp.ext ?_ ?_))) ?_
  · exact (congrArg (p.1.1 + ·) (smul_zero t)).trans (add_zero _)
  · exact (congrArg (p.1.2.1 + ·) (smul_zero t)).trans (add_zero _)
  · exact (congrArg (ZSp.par p.1.2.2 + ·) (smul_zero t)).trans (add_zero _)
  · rfl
  · exact (congrArg (p.2 + ·) (smul_zero t)).trans (add_zero _)

/-- **`O` contains the points `p + (0, 0, h, 0)`** in the domains, if `h` changes only the `ℝ`-component and vanishes on the discs at the pairs and at the points of `Υ` and `Ξ`. -/
theorem shiftBy_mem {h : X.Rest 0} (h1 : ∀ q, ∀ y ∈ X.𝓕.𝔅.disc (pairPt (B := X.B) q), X.val y h = 0) (h2 : ∀ y, (X.val y h).2 = 0) (h3 : ∀ i, ∀ y ∈ X.A.Υ i, X.val y h = 0)
    (h4 : ∀ z ∈ X.K.pts, X.val z h = 0) {p : X.Sp 0} (hp : p ∈ X.O) (m1 : shiftBy h p ∈ X.U) (m2 : (shiftBy h p).1 ∈ tgtDom X.hβ X.𝓕.𝔅 X.R X.hB) (m3 : pert h p.1.2.2 ∈ X.K.dom X.L X.hB) :
    shiftBy h p ∈ X.O := by
  obtain ⟨⟨k1, k2, k3, k4, k5⟩, k6⟩ := mem_O_iff.1 hp
  exact mem_O_iff.2 ⟨⟨m1, m2, m3, tgt_pert h1 h2 k4, kap_pert h3 h4 k3 k5 m3⟩, (anchorLevel_pert h3 _).trans k6⟩

/-- **The line `p + t (0, 0, h, 0)` lies in `O` for small `t`.** -/
theorem eventually_line_mem {h : X.Rest 0} (h1 : ∀ q, ∀ y ∈ X.𝓕.𝔅.disc (pairPt (B := X.B) q), X.val y h = 0) (h2 : ∀ y, (X.val y h).2 = 0) (h3 : ∀ i, ∀ y ∈ X.A.Υ i, X.val y h = 0)
    (h4 : ∀ z ∈ X.K.pts, X.val z h = 0) {p w : X.Sp 0} (hp : p ∈ X.O) (hw : ∀ t : ℝ, p + t • w = shiftBy (t • h) p) : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • w ∈ X.O := by
  have hc : Continuous fun t : ℝ => p + t • w := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : p + (0 : ℝ) • w = p := by rw [zero_smul, add_zero]
  have k := (mem_O_iff.1 hp).1
  obtain ⟨-, V, hV, hV'⟩ := isRelOpen_tgtDom X.hβ X.𝓕.𝔅 X.R X.hB
  have n1 : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • w ∈ X.U := hc.continuousAt.preimage_mem_nhds (by rw [h0]; exact X.isOpen_U.mem_nhds k.1)
  have n2 : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • w ∈ Prod.fst ⁻¹' V := hc.continuousAt.preimage_mem_nhds (by rw [h0]; exact (hV.preimage continuous_fst).mem_nhds (hV'.subset k.2.1).1)
  have n3 : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • w ∈ (fun p : X.Sp 0 => p.1.2.2) ⁻¹' X.K.dom X.L X.hB := hc.continuousAt.preimage_mem_nhds (by
    rw [h0]; exact ((X.K.isOpen_dom X.L X.hB).preimage (continuous_snd.comp (continuous_snd.comp continuous_fst))).mem_nhds k.2.2.1)
  filter_upwards [n1, n2, n3] with t m1 m2 m3
  rw [hw t] at m1 m2 m3 ⊢
  have hs : ∀ y, X.val y h = 0 → X.val y (t • h) = 0 := fun y hy => by rw [map_smul, hy, smul_zero]
  exact shiftBy_mem (fun q y hy => hs y (h1 q y hy)) (fun y => by rw [map_smul, Prod.smul_snd, h2, smul_zero]) (fun i y hy => hs y (h3 i y hy)) (fun z hz => hs z (h4 z hz)) hp m1
    (hV'.symm.subset ⟨m2, show ∀ m, 0 ≤ p.1.1 m from r_nonneg hp⟩) m3

/-- **An automorphism `f ≠ Id` moves a point off the discs at the pairs** and off a given finite set. -/
theorem exists_moved_pt {f : X.Aut} (hf : f ≠ Building.Iso.refl _) {T : Set (NodedSurface.sigma X.Y).S} (hT : T.Finite) :
    ∃ y, f.φ.φ y ≠ y ∧ (∀ q, y ∉ X.𝓕.𝔅.disc (pairPt (B := X.B) q)) ∧ y ∉ T := by
  obtain ⟨c, y, hy, hfy⟩ : ∃ c, ∃ y ∉ (X.𝓕.S.G c).𝒟.union, f.φ.φ ⟨c, y⟩ ≠ ⟨c, y⟩ := by
    by_contra hc
    push Not at hc
    exact hf (BuildingFamily.canon_faithful X.hP (X.𝓕.agrees_parO X.center) (a := gluePar X.center.1) fun c y hy => congrArg _ (hc c y hy))
  have hs : Continuous fun y : (X.Y c).S => (⟨c, y⟩ : (NodedSurface.sigma X.Y).S) := continuous_sigmaMk (σ := fun c => (X.Y c).S)
  have hN : IsOpen ({y | y ∉ (X.𝓕.S.G c).𝒟.union} ∩ {y | f.φ.φ ⟨c, y⟩ ≠ ⟨c, y⟩}) :=
    isClosed_union.isOpen_compl.inter (isOpen_ne_fun (f.φ.φ.continuous.comp hs) hs)
  obtain ⟨z, ⟨h1, h2⟩, h3⟩ := exists_mem_open_notMem_finite hN (hT.preimage (f := fun y : (X.Y c).S => (⟨c, y⟩ : (NodedSurface.sigma X.Y).S)) fun _ _ _ _ h => sigma_mk_injective (β := fun c => (X.Y c).S) h) ⟨y, hy, hfy⟩
  refine ⟨⟨c, z⟩, h2, fun q hq => h1 ?_, h3⟩
  obtain ⟨c', x, h4, -⟩ := mem_nodes_sigma.1 (pairPt_nodes' (B := X.B) q.1 q.2)
  rw [show pairPt q = ⟨c', x.1⟩ from h4, disc_eq (hB := X.hB)] at hq
  obtain ⟨z', h5, h6⟩ := hq
  obtain rfl : c' = c := congrArg Sigma.fst h6
  obtain rfl : z' = z := sigma_mk_injective (β := fun c => (X.Y c).S) h6
  rw [X.𝓕.discs] at h5
  exact mem_union.2 ⟨x, h5⟩

/-- **For `f ≠ Id` and a point `x` of level `1` with `f ∗ x = x` there is a line in `O` through `x` whose direction is moved by the derivative of `f ∗ ·`.** -/
theorem exists_moved_line {f : X.Aut} (hf : f ≠ Building.Iso.refl _) {x : X.Sp 1} (hx : X.Sp.toBase 1 x ∈ X.O) :
    ∃ w : X.Sp 1, (∀ᶠ t in 𝓝 (0 : ℝ), X.Sp.toBase 1 (x + t • w) ∈ X.O) ∧ (act f (X.Sp.toBase 1 x) = X.Sp.toBase 1 x → scDeriv univ (act f) x (X.Sp.toBase 1 w) ≠ X.Sp.toBase 1 w) := by
  have hpt : ((endSystem δ X.hB).pts).Finite := X.hB.finite_special.subset fun y hy => ((mem_pts_iff X.hB).1 hy).elim (fun h => BuildingData.punct_subset_special h) fun h => Or.inr h
  set T : Set (NodedSurface.sigma X.Y).S := (endSystem δ X.hB).pts ∪ ((⋃ i, (X.A.Υ i : Set (NodedSurface.sigma X.Y).S)) ∪ X.K.pts)
  have hT : T.Finite := hpt.union ((finite_iUnion fun i => (X.A.Υ i).finite_toSet).union X.K.pts.finite_toSet)
  obtain ⟨y, h1, h2, h3⟩ := exists_moved_pt hf hT
  let W : Set (NodedSurface.sigma X.Y).S := ({f.φ.φ y}ᶜ ∩ Tᶜ) ∩ ⋂ q, (X.𝓕.𝔅.disc (pairPt (B := X.B) q))ᶜ
  have := finite_pEnd X.hB
  have hW : IsOpen W := (isOpen_compl_singleton.inter hT.isClosed.isOpen_compl).inter (isOpen_iInter_of_finite fun q => (isClosed_disc (X.𝓕.𝔅.isHolChart (pairPt_mem q)).2).isOpen_compl)
  have hyW : y ∈ W := ⟨⟨fun h => h1 (mem_singleton_iff.1 h).symm, h3⟩, mem_iInter.2 h2⟩
  obtain ⟨h, b, b1, b2, b3⟩ := exists_bumpVec (N := X.N) (hB := X.hB) hW (fun x hx h => h.1.2 (Or.inl hx)) hyW 1
  replace b3 : ∀ z, X.val z (X.Rest.toBase 1 h) = (b z, 0) := b3
  obtain ⟨w, hw⟩ := X.exists_vec 1 h
  have hz : ∀ z, z ∉ W → X.val z (X.Rest.toBase 1 h) = 0 := fun z hz => by rw [b3, b2 z hz]; rfl
  have hl : ∀ t : ℝ, X.Sp.toBase 1 (x + t • w) = X.Sp.toBase 1 x + t • X.Sp.toBase 1 w := fun t => by rw [map_add, map_smul]
  refine ⟨w, ?_, fun hfix hd => ?_⟩
  · simp only [hl]
    exact eventually_line_mem (fun q z h => hz z fun h' => mem_iInter.1 h'.2 q h) (fun z => by rw [b3]) (fun i z h => hz z fun h' => h'.1.2 (Or.inr (Or.inl (mem_iUnion.2 ⟨i, h⟩))))
      (fun z h => hz z fun h' => h'.1.2 (Or.inr (Or.inr h))) hx (hw _)
  · have hn : ∀ z ∉ X.B.punct, IsScSmooth (E := X.Sp) (F := ScBanach.const (ℝ × RN X.N)) univ fun p => mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 z := fun z hz =>
      IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _) (isScSmooth_mapOf X.𝓕.𝔅 X.L X.hB hz)
        (((Neck.sndSc _ _).comp ((Neck.sndSc _ _).comp (Neck.fstSc (GSp δ X.hB X.N) _))).isScSmooth (isScDomain_univ _)) (mapsTo_univ _ _)
    have hyp : y ∉ X.B.punct := fun h => h3 (Or.inl ((mem_pts_iff X.hB).2 (Or.inl h)))
    have hfy : f.φ.φ y ∉ X.B.punct := fun h => hyp (((f.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt).mem_punct y).2 h)
    have hline : ∀ z (hz : z ∉ X.B.punct), scDeriv (E := X.Sp) (F := ScBanach.const (ℝ × RN X.N)) univ (fun p : X.Sp 0 => mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 z) x (X.Sp.toBase 1 w) = ((b z, 0) : ℝ × RN X.N) := fun z hz' =>
      scDeriv_of_line (G := ScBanach.const (ℝ × RN X.N)) (hn z hz' 1).1 fun t => by
        rw [hl t, hw _ t]
        exact (mapOf_pert _ _).trans (congrArg (_ + ·) (((X.val z).map_smul t _).trans (congrArg (t • ·) (b3 z))))
    have hcomp : (fun p : X.Sp 0 => mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 (f.φ.φ y)) ∘ act f = fun p : X.Sp 0 => mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y := funext fun q => by
      refine ((X.𝓕.smulP_isPullOf X.h₀ f (X.hP f) q).1 _ hfy).trans ?_
      rw [show f.symm.φ.φ (f.φ.φ y) = y from f.φ.φ.symm_apply_apply y]
    have e1 := scDeriv_comp_apply_of_isScDomain (isScDomain_univ _) (isScDomain_univ _) ((isScSmooth_act f) 1).1 ((hn _ hfy) 1).1 (mapsTo_univ _ _) (x := x) (mem_univ _) (X.Sp.toBase 1 w)
    have e2 : levelMap (act f) 1 x = x := levelMap_eq_of_toBase_eq hfix.symm
    rw [hcomp, hd, e2, hline _ hfy, hline _ hyp, b1, b2 _ fun h => h.1.1 rfl] at e1
    exact zero_ne_one (congrArg Prod.fst e1)

/-- **An element of `G` which fixes a smooth point of `O` and acts trivially on the tangent space there is the identity** (9.5; HWZ 2021, Definition 19.5.6). -/
theorem isTangentFaithfulAt (hX : X.IsFull) (y : (X.uniformizer hX).P.SmoothLevel) : IsTangentFaithfulAt (X.uniformizer hX) y := by
  intro g hgy hT'
  by_contra hg
  have hg' : g.down ≠ Building.Iso.refl _ := fun h => hg (ULift.ext _ _ h)
  let g' : X.Grp := g
  let χ := saURetractChart X.isScRetract ⟨_, X.center_mem⟩
  have hχ : (X.uniformizer hX).P.IsChart χ := X.polyfold.isChart_of_mem (mem_singleton _)
  let x₀ := (X.uniformizer hX).P.levelVal 1 ((X.uniformizer hX).P.smoothIncl y 1)
  have hx₀ : x₀ ∈ (X.uniformizer hX).P.levelSet 1 := ((X.uniformizer hX).P.smoothIncl y 1).2
  set x : X.Sp 1 := levelLift χ 1 x₀
  have hxb : X.Sp.toBase 1 x = x₀.down.1 := (X.uniformizer hX).P.toBase_levelLift hχ (mem_univ _) hx₀
  have hxm : X.Sp.toBase 1 x ∈ X.O := by rw [hxb]; exact x₀.down.2
  obtain ⟨w, h1, h2⟩ := exists_moved_line hg' hxm
  have hfix : act g.down (X.Sp.toBase 1 x) = X.Sp.toBase 1 x := by
    rw [hxb]; exact congrArg (fun q : X.Space => q.down.1) hgy
  set u : X.Sp 0 := X.Sp.toBase 1 w
  have hu : (x, u) ∈ retractTangent χ.model.E χ.model.C χ.model.O := mem_retractTangent_of_line X.isScRetract h1
  let ξ : (X.uniformizer hX).P.TangentSpace := TangentSpace.mk (TangentPre.ofVec hχ hu)
  have hξ : ξ ∈ (X.uniformizer hX).P.tangentFiber ((X.uniformizer hX).P.smoothIncl y 1) := by
    refine MPolyfold.level_ext ?_
    change χ.symm (χ.model.E.toBase 1 (levelLift χ 1 x₀)) = x₀
    exact (congrArg χ.symm ((X.uniformizer hX).P.toBase_levelLift hχ (mem_univ _) hx₀)).trans (χ.symm_apply_apply (mem_univ _))
  have hL := tangentChartMap_tangentMap ((X.uniformizer hX).smooth_smul g) hχ hχ (α := ξ) (mem_univ _) (mem_univ _)
  rw [show tangentMap ((X.uniformizer hX).smooth_smul g) ξ = ξ from hT' ξ hξ, tangentChartMap_mk_ofVec hχ hu] at hL
  have hfd : TangentPre.fdom χ (fun q : X.Space => g' • q) χ = χ.source := by
    ext q; exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
  have heq : EqOn (act g.down) (χ ∘ (fun q : X.Space => g' • q) ∘ χ.symm) χ.model.O := fun z hz => by
    have h3 : (χ.symm z).down.1 = z := χ.apply_symm_apply hz
    change act g.down z = act g.down (χ.symm z).down.1
    rw [h3]
  have hm : MapsTo (act g.down) X.O X.O := fun z hz => act_mem g.down hz
  have hs : IsScSmoothRetractMap X.Sp {p | ∀ m, 0 ≤ p.1.1 m} X.O X.Sp {p | ∀ m, 0 ≤ p.1.1 m} X.O (act g.down) :=
    ⟨hm, fun R' _ => (isScSmooth_act g.down).comp R'.isScDomain (isScDomain_univ _) R'.isScSmooth (mapsTo_univ _ _)⟩
  have e1 : u = (retractTangentMap χ.model.E χ.model.C (χ '' TangentPre.fdom χ (fun q : X.Space => g' • q) χ) (χ ∘ (fun q : X.Space => g' • q) ∘ χ.symm) (x, u)).2 := congrArg Prod.snd hL
  rw [hfd, χ.image_source] at e1
  have e2 := congrArg Prod.snd (retractTangentMap_congr hs X.isScRetract heq hu)
  exact h2 hfix ((retractTangentMap_snd_of_ambient (isScSmooth_act g.down) X.isScRetract hm hu).symm.trans (e2.trans e1.symm))

end ChartData

/-- **The charts at buildings are tangent-faithful at every smooth point.** -/
theorem isTangentFaithfulAt_buildingUniformizers {𝒞 : ChartData δ → Prop} (Ψ : (buildingUniformizers δ 𝒞).Unif) (y : Ψ.1.P.SmoothLevel) : IsTangentFaithfulAt Ψ.1 y := by
  obtain ⟨_, a, -, X, hX, -, rfl⟩ := Ψ
  exact ChartData.isTangentFaithfulAt hX y

end SFT
