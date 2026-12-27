import SFT.Lift.CentredCovering
import SFT.Lift.LocallyConstant
import SFT.Lift.ChartMarkersExample
import SFT.Building.BuildingTheorem

/-!
# The polyfold of stable buildings with numbered punctures and asymptotic markers

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 15 and 17, Theorems 3.2 and 3.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (2021), Definitions 17.1.1,
17.1.8, 17.1.30 and 17.8.13. A decoration of a building consists of a numbering of its free punctures and of its marked points and of an asymptotic marker at every free puncture, which is sent to a chosen base
point of the orbit; `DecoClass bp α` is the finite set of the decorations of `α` up to the choice of the rays. An isomorphism of buildings carries decorations to decorations.

* **`decoFunctor δ bp`**: the functor `α ↦ DecoClass bp α` on the category of stable buildings.
* **`decoSystem bp 𝒬`**: this functor is locally trivial along the uniformizers of the buildings. Over the chart at `α₀` the model of the fibres is the set of the decorations of `α₀`, with the action of `Aut(α₀)`,
  and the bijections are the transports `T_p` from `α₀` to the glued building `Ψ(p)`.
* **`decorated bp 𝒬`**: the category of the pairs `(α, d)`, with its topology; **`decoratedPolyfold bp 𝒬`**: its polyfold structure; `decoratedPolyfold_isTame`, **`degIndex_decoratedPolyfold`**: it is tame, and the
  degeneracy index at `(α, d)` is the number of interfaces of `α`.
* **`decoratedCovering`**: the functor `(α, d) ↦ α` is a proper polyfold covering functor over the polyfold structure given by the uniformizers which are centred at the object.
  `centredStructure_buildings_class`: this structure defines the same polyfold class as the one of all uniformizers.
* **`decorated_theorem`**: a summary for a closed manifold. **`exists_decorated_ellipsoid`**: an example over the ellipsoid, where fibres have more than one element.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open BuildingDisks NodedSurface ChartData Building
open GroupoidStr (TransitionSet)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. The functor of the decorations -/

variable (δ) in
/-- **The functor `α ↦ DecoClass bp α`** on the category of stable buildings. -/
def decoFunctor (bp : orbits H → Q) : FiberFunctor (buildings δ) where
  V a := ULift.{1} (DecoClass bp a.1)
  map φ := Equiv.ulift.trans ((DecoClass.mapIso (bp := bp) le_rfl (δ.δ 0).pos (δ.δ 0).lt φ.1.2.2).trans Equiv.ulift.symm)
  act_unit := by
    rintro ⟨a, ⟨d⟩⟩ h
    exact Sigma.ext rfl (heq_of_eq (ULift.ext _ _ (DecoClass.mapIso_refl _ _ _ d)))
  act_comp := by
    rintro ⟨⟨β, γ, g⟩, m, m'⟩ ⟨⟨α, β', f⟩, l, l'⟩ h ⟨a, ⟨d⟩⟩ h'
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    obtain rfl : a = (α, l) := h'
    have key : ∀ (χ : (buildings δ).Mor) (_ : χ = (⟨α, γ, f.trans g⟩, l, m')) (h : (α, l) = (buildings δ).toGroupoidStr.src χ),
        GroupoidalCategory.sigmaAct (V := fun a : (buildings δ).Obj => ULift.{1} (DecoClass bp a.1)) (buildings δ).toGroupoidStr.src (buildings δ).toGroupoidStr.tgt
          (fun φ => Equiv.ulift.trans ((DecoClass.mapIso (bp := bp) le_rfl (δ.δ 0).pos (δ.δ 0).lt φ.1.2.2).trans Equiv.ulift.symm)) χ ⟨(α, l), ⟨d⟩⟩ h =
          ⟨(γ, m'), ⟨DecoClass.mapIso (bp := bp) le_rfl (δ.δ 0).pos (δ.δ 0).lt (f.trans g) d⟩⟩ := by
      rintro _ rfl _
      rfl
    refine (key _ (BldMor.comp_mk _ _ _ _ _ _) _).trans ?_
    exact Sigma.ext rfl (heq_of_eq (ULift.ext _ _ (DecoClass.mapIso_trans _ _ _ f g d)))

variable {bp : orbits H → Q}

theorem decoFunctor_act_iff {φ : (buildings δ).Mor} {a b : (buildings δ).Obj} (hs : (buildings δ).toGroupoidStr.src φ = a) (ht : (buildings δ).toGroupoidStr.tgt φ = b)
    (v : (decoFunctor δ bp).V a) (w : (decoFunctor δ bp).V b) :
    (decoFunctor δ bp).act φ ((decoFunctor δ bp).objMk a v) hs.symm = (decoFunctor δ bp).objMk b w ↔ DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt (morIso hs ht) v.down = w.down := by
  subst hs; subst ht
  constructor
  · intro h
    exact congrArg ULift.down (FiberFunctor.mk_injective (D := decoFunctor δ bp) h)
  · intro h
    exact congrArg _ (ULift.ext _ _ h)

variable [CompactSpace Q]

/-! ## 2. The local triviality along the charts -/

section Charts

variable (X : ChartData δ) (hX : X.IsFull)

variable (bp) in
/-- The decorations of the building at the centre. -/
def ChartSh : Type 1 := ULift.{1} (DecoClass bp (bld X.hB))

/-- `Aut(α₀)` acts on the decorations of `α₀`. -/
instance : MulAction X.Grp (ChartSh bp X) where
  smul f d := ULift.up (DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt f.down d.down)
  one_smul d := ULift.ext _ _ (DecoClass.mapIso_refl _ _ _ d.down)
  mul_smul f g d := ULift.ext _ _ (DecoClass.mapIso_trans _ _ _ g.down f.down d.down)

theorem chartSh_smul_down (f : X.Grp) (d : ChartSh bp X) : (f • d).down = DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt f.down d.down := rfl

instance : Finite (ChartSh bp X) := by
  have := DecoClass.finite (bp := bp) le_rfl (δ.δ 0).pos (δ.δ 0).lt (bld X.hB)
  exact Finite.of_equiv _ Equiv.ulift.symm

variable {X}

/-- The transport `T_p` from the building at the centre to `Ψ(p)`. -/
def chartT (x : X.Space) : ChartSh bp X ≃ (decoFunctor δ bp).V (ChartData.obj x) := Equiv.ulift.trans ((transport bp x.down.2).trans Equiv.ulift.symm)

theorem act_chartT_iff {X' : ChartData δ} {hX : X.IsFull} {hX' : X'.IsFull} (b : (X.uniformizer hX).Trans (X'.uniformizer hX')) (d : ChartSh bp X) (d' : ChartSh bp X') :
    (decoFunctor δ bp).act b.mor ((decoFunctor δ bp).objMk _ (chartT (trSrc b) d)) b.src_mor.symm = (decoFunctor δ bp).objMk _ (chartT (trTgt b) d') ↔ Carries (trIso b) d.down d'.down :=
  decoFunctor_act_iff b.src_mor b.tgt_mor _ _

theorem chart_equivariant (g : X.Grp) (x : X.Space) (d : ChartSh bp X) :
    (decoFunctor δ bp).act (famMor g x) ((decoFunctor δ bp).objMk _ (chartT x d)) rfl = (decoFunctor δ bp).objMk _ (chartT (g • x) (g • d)) :=
  (decoFunctor_act_iff (φ := famMor g x) (a := ChartData.obj x) (b := ChartData.obj (g • x)) rfl rfl _ _).2 (carries_famIso g.down x.down.2 (g • x).down.2 rfl d.down)

end Charts

/-! The same for a uniformizer which is only known to be equal to that of a chart. -/

section Transfer

variable {X X' : ChartData δ} {hX : X.IsFull} {hX' : X'.IsFull}

/-- The action for a uniformizer which is equal to that of a chart. -/
@[instance_reducible]
def decoActOf : ∀ U : (buildings δ).Uniformizer, U = X.uniformizer hX → MulAction U.G (ChartSh bp X)
  | _, rfl => (inferInstance : MulAction X.Grp (ChartSh bp X))

/-- The transports for a uniformizer which is equal to that of a chart. -/
def decoTOf : ∀ U : (buildings δ).Uniformizer, U = X.uniformizer hX → ∀ x : U.O, ChartSh bp X ≃ (decoFunctor δ bp).V (U.obj x)
  | _, rfl, x => chartT (X := X) x

theorem decoEquivariantOf : ∀ (U : (buildings δ).Uniformizer) (h : U = X.uniformizer hX) (g : U.G) (x : U.O) (d : ChartSh bp X), letI := decoActOf (bp := bp) U h
    (decoFunctor δ bp).act (U.functor.mor (g, x)) ((decoFunctor δ bp).objMk _ (decoTOf U h x d)) (U.functor.src_mor (g, x)).symm = (decoFunctor δ bp).objMk _ (decoTOf U h (g • x) (g • d))
  | _, rfl, g, x, d => chart_equivariant (X := X) g x d

theorem decoLocallyConstantOf {𝒞 : ChartData δ → Prop} (𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)) : ∀ (U U' : (basicOf _ 𝒬.T).U.Unif) (h : U.1 = X.uniformizer hX) (h' : U'.1 = X'.uniformizer hX')
    (a₀ : (basicOf _ 𝒬.T).rep.Tr U U') (d : ChartSh bp X) (d' : ChartSh bp X'),
    (decoFunctor δ bp).act a₀.mor ((decoFunctor δ bp).objMk _ (decoTOf U.1 h a₀.src d)) a₀.src_mor.symm = (decoFunctor δ bp).objMk _ (decoTOf U'.1 h' a₀.tgt d') →
      ∀ᶠ a : (basicOf _ 𝒬.T).rep.Tr U U' in 𝓝 a₀, (decoFunctor δ bp).act a.mor ((decoFunctor δ bp).objMk _ (decoTOf U.1 h a.src d)) a.src_mor.symm = (decoFunctor δ bp).objMk _ (decoTOf U'.1 h' a.tgt d')
  | ⟨_, m⟩, ⟨_, m'⟩, rfl, rfl, a₀, d, d', e => 
    (ChartData.eventually_carries (hX := hX) (hX' := hX') 𝒬 m m' a₀ ((act_chartT_iff (hX := hX) (hX' := hX') a₀ d d').1 e)).mono
      fun a ha => (act_chartT_iff (hX := hX) (hX' := hX') a d d').2 ha

end Transfer

section System

variable {𝒞 : ChartData δ → Prop} (𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞))

theorem exists_chart (Ψ : 𝒬.construction.Unif) : ∃ X : ChartData δ, ∃ hX : X.IsFull, Ψ.1.toUniformizer = X.uniformizer hX := by
  obtain ⟨Ψ, α, h⟩ := Ψ
  obtain ⟨X, hX, -, e⟩ := h.2
  exact ⟨X, hX, e⟩

/-- The chart of a uniformizer. -/
def chartOf (Ψ : 𝒬.construction.Unif) : ChartData δ := (exists_chart 𝒬 Ψ).choose

theorem chartOf_isFull (Ψ : 𝒬.construction.Unif) : (chartOf 𝒬 Ψ).IsFull := (exists_chart 𝒬 Ψ).choose_spec.choose

theorem chartOf_spec (Ψ : 𝒬.construction.Unif) : Ψ.1.toUniformizer = (chartOf 𝒬 Ψ).uniformizer (chartOf_isFull 𝒬 Ψ) := (exists_chart 𝒬 Ψ).choose_spec.choose_spec

variable (bp) in
/-- **The decorations are locally trivial along the uniformizers of the buildings.** -/
def decoSystem : LocalSystem 𝒬.construction (decoFunctor δ bp) where
  Sh Ψ := ChartSh bp (chartOf 𝒬 Ψ)
  act Ψ := decoActOf Ψ.1.toUniformizer (chartOf_spec 𝒬 Ψ)
  fin Ψ := (inferInstance : Finite (ChartSh bp (chartOf 𝒬 Ψ)))
  T Ψ := decoTOf Ψ.1.toUniformizer (chartOf_spec 𝒬 Ψ)
  equivariant Ψ := decoEquivariantOf Ψ.1.toUniformizer (chartOf_spec 𝒬 Ψ)
  locallyConstant Ψ Ψ' := decoLocallyConstantOf 𝒬 (BasicConstruction.toUnif _ Ψ) (BasicConstruction.toUnif _ Ψ') (chartOf_spec 𝒬 Ψ) (chartOf_spec 𝒬 Ψ')

/-! ## 3. The category of the decorated buildings and its polyfold structure -/

theorem buildings_hcov : 𝒬.construction.HasCoveringUniformizers := BasicConstruction.hasCoveringUniformizers_toPolyfoldConstruction 𝒬.metrizable_natTop

variable (bp) in
/-- **The category of the stable buildings with decorations**: the pairs `(α, d)`, `d ∈ DecoClass bp α`; the morphisms `(α, d) → (α', d')` are the isomorphisms `f : α → α'` with `f_* d = d'`. The orbit space
carries the finest topology for which all maps `p ↦ [Ψ(p), T_p d]` are continuous; it is metrizable. -/
def decorated : GCT.{1} := (decoSystem bp 𝒬).total (buildings_hcov 𝒬)

variable (bp) in
/-- **The polyfold structure of the decorated buildings** (Definition 17.1.8), with the uniformizers `p ↦ (Ψ(p), T_p d)`. No condition on the centres of the uniformizers is needed. -/
def decoratedPolyfold : (decorated bp 𝒬).PolyfoldConstruction := (decoSystem bp 𝒬).totalPolyfold (buildings_hcov 𝒬)

theorem buildings_isTame : 𝒬.construction.IsTame := (buildings_tame 𝒬).1

/-- **The degeneracy index of `α` is the number of its interfaces.** -/
theorem degIndex_buildings (a : (buildings δ).Obj) : 𝒬.construction.degIndex a = a.1.data.top := by
  obtain ⟨Ψ, hΨ⟩ := mem_iUnion.1 ((buildings_hcov 𝒬).symm ▸ mem_univ ((buildings δ).toGroupoidStr.π a))
  obtain ⟨x, hx⟩ := Ψ.1.mem_footprint_iff.1 hΨ
  have h1 : (buildings δ).toGroupoidStr.Isomorphic (Ψ.1.obj x) a := (buildings δ).toGroupoidStr.π_eq_π_iff.1 hx
  rw [GCT.PolyfoldConstruction.degIndex_eq (S := 𝒬.construction) Ψ h1]
  obtain ⟨f⟩ := (namedBuildings_isomorphic_iff _ _ _ _ _).1 h1
  exact ((buildings_tame 𝒬).2.1 (BasicConstruction.toUnif _ Ψ) x).trans f.top.symm

/-- **The polyfold structure of the decorated buildings is tame.** -/
theorem decoratedPolyfold_isTame : (decoratedPolyfold bp 𝒬).IsTame := (decoSystem bp 𝒬).totalPolyfold_isTame _ (buildings_isTame 𝒬)

/-- **The degeneracy index at `(α, d)` is the number of interfaces of `α`.** -/
theorem degIndex_decoratedPolyfold (e : (decoFunctor δ bp).EObj) : (decoratedPolyfold bp 𝒬).degIndex e = e.1.1.data.top :=
  ((decoSystem bp 𝒬).degIndex_totalPolyfold (buildings_hcov 𝒬) e).trans (degIndex_buildings 𝒬 e.1)

/-- The uniformizers of the decorated buildings cover the orbit space. -/
theorem decorated_hcov : (decoratedPolyfold bp 𝒬).HasCoveringUniformizers := by
  refine eq_univ_of_forall fun z => ?_
  induction z using Quotient.inductionOn with | h e => ?_
  obtain ⟨Ψ, hΨ⟩ := mem_iUnion.1 ((buildings_hcov 𝒬).symm ▸ mem_univ ((buildings δ).toGroupoidStr.π e.1))
  obtain ⟨x, hx⟩ := Ψ.1.mem_footprint_iff.1 hΨ
  obtain ⟨φ, h1, h2⟩ := (buildings δ).toGroupoidStr.π_eq_π_iff.1 hx.symm
  obtain ⟨d, hd⟩ := LocalSystem.exists_pt (L := decoSystem bp 𝒬) (Ψ := Ψ) (x := x) (e := (decoFunctor δ bp).act φ e h1.symm) h2
  refine mem_iUnion.2 ⟨⟨(decoSystem bp 𝒬).sheet (buildings_hcov 𝒬) Ψ d, (decoSystem bp 𝒬).exists_sheet_mem Ψ d⟩, ?_⟩
  refine ((decoSystem bp 𝒬).sheet (buildings_hcov 𝒬) Ψ d).mem_footprint_iff.2 ⟨x, ?_⟩
  exact ((decoFunctor δ bp).groupoid.π_eq_π_iff.2 (FiberFunctor.isomorphic_iff.2 ⟨φ, h1.symm, hd.symm⟩)).symm

/-! ## 4. The covering functor -/

/-- Every class of stable buildings has a uniformizer which is centred at an object of the class. -/
theorem hasCentredClasses (h𝒞 : HoldsForSmall 𝒞) : HasCentredClasses 𝒬.construction := by
  intro z
  induction z using Quotient.inductionOn with | h a => ?_
  obtain ⟨α, m⟩ := a
  obtain ⟨X, -, ⟨e⟩, -⟩ := Building.exists_chartData δ α GWMemoir.Neck.isCutoff_stdCutoff
  obtain ⟨W, hW, h1⟩ := h𝒞 X
  obtain ⟨U, a1, a2, a3, a4, h2, -, h3⟩ := X.exists_isFull hW
  have h4 := h1 U a1 a2 a3 a4 h2
  generalize hX' : X.withU U a1 a2 a3 a4 = X' at h3 h4
  have e' : Nonempty (Building.Iso (bld X'.hB) α) := by subst hX'; exact ⟨e⟩
  obtain ⟨e'⟩ := e'
  obtain ⟨Φ, -⟩ := X'.exists_isoCenter
  have h5 : X'.uniformizer h3 ∈ (buildingUniformizers δ 𝒞).F (ChartData.obj X'.centerPt) := ⟨ChartData.uniformizer_isAt h3 X'.centerPt, X', h3, h4, rfl⟩
  exact ⟨ChartData.obj X'.centerPt, (namedBuildings_π_eq_iff _ _ _ _ _).2 ⟨Φ.symm.trans e'⟩, BasicConstruction.toLocalUniformizer 𝒬.metrizable_natTop h5, h5, ChartData.uniformizer_isCentredAt h3⟩

/-- **The polyfold structure given by the centred uniformizers defines the same polyfold class** on the space of stable buildings as the one of all uniformizers. -/
theorem centredStructure_buildings_class (h𝒞 : HoldsForSmall 𝒞) : ∃ h' : (centredStructure 𝒬.construction).IsZhou,
    (centredStructure 𝒬.construction).polyfoldClass h' = 𝒬.construction.polyfoldClass 𝒬.isZhou_isEffective.2.1 :=
  ⟨(restrictF_isZhou_iff _ (hasCentredClasses 𝒬 h𝒞).hcov).2 𝒬.isZhou_isEffective.2.1, restrictF_polyfoldClass _ _ _⟩

/-- Every building has a decoration, if the base points lie on the orbits. -/
theorem nonempty_decoFunctor (hbp : IsBase H bp) (a : (buildings δ).Obj) : Nonempty ((decoFunctor δ bp).V a) :=
  let ⟨d⟩ := DecoClass.nonempty le_rfl (δ.δ 0).pos (δ.δ 0).lt hbp a.1; ⟨⟨d⟩⟩

/-- **The functor `(α, d) ↦ α` is a proper polyfold covering functor** (Definition 17.8.13), over the polyfold structure of the stable buildings given by the centred uniformizers. -/
def decoratedCovering (h𝒞 : HoldsForSmall 𝒞) (hbp : IsBase H bp) : ProperPolyfoldCoveringFunctor (decorated bp 𝒬) 𝒬.gct :=
  have : ∀ a : 𝒬.gct.Obj, Nonempty ((decoFunctor δ bp).V a) := nonempty_decoFunctor hbp
  (decoSystem bp 𝒬).centredFunctor (hasCentredClasses 𝒬 h𝒞) (buildings_hcov 𝒬)

theorem decoratedCovering_spec (h𝒞 : HoldsForSmall 𝒞) (hbp : IsBase H bp) :
    (decoratedCovering 𝒬 h𝒞 hbp).P = (decoFunctor δ bp).proj ∧ (decoratedCovering 𝒬 h𝒞 hbp).S.SB = centredStructure 𝒬.construction :=
  have : ∀ a : 𝒬.gct.Obj, Nonempty ((decoFunctor δ bp).V a) := nonempty_decoFunctor hbp
  (decoSystem bp 𝒬).centredFunctor_spec (hasCentredClasses 𝒬 h𝒞) (buildings_hcov 𝒬)

end System

/-! ## 5. Summary and example -/

/-- The fibre of `(α, d) ↦ α` over `α` is `DecoClass bp α`. -/
theorem ncard_fibre (a : (buildings δ).Obj) : {e : (decoFunctor δ bp).EObj | e.1 = a}.ncard = Nat.card (DecoClass bp a.1) := by
  have h : {e : (decoFunctor δ bp).EObj | e.1 = a} = range fun d : DecoClass bp a.1 => (decoFunctor δ bp).objMk a ⟨d⟩ := by
    ext e
    constructor
    · intro h
      obtain ⟨d, hd⟩ := FiberFunctor.exists_mk (D := decoFunctor δ bp) h
      exact ⟨d.down, hd⟩
    · rintro ⟨d, rfl⟩; rfl
  rw [h, ← image_univ, ncard_image_of_injective _ fun d d' hd => congrArg ULift.down (FiberFunctor.mk_injective (D := decoFunctor δ bp) hd), ncard_univ]

variable (δ) in
/-- **The space of stable buildings with numbered punctures, numbered marked points and asymptotic markers**, over a closed manifold with a stable Hamiltonian structure and with base points on the periodic orbits.

1. The category of the pairs `(α, d)` has a tame polyfold structure whose uniformizers cover the orbit space; the degeneracy index at `(α, d)` is the number of interfaces of `α`.
2. The functor `(α, d) ↦ α` is a proper polyfold covering functor, over the polyfold structure of the stable buildings given by the centred uniformizers, and this structure defines the polyfold class of the
   space of stable buildings.
3. The fibre over `α` is the finite nonempty set of the classes of decorations of `α`. -/
theorem decorated_theorem (hbp : IsBase H bp) :
    let 𝒬 := buildingsData δ
    ((decoratedPolyfold bp 𝒬).HasCoveringUniformizers ∧ (decoratedPolyfold bp 𝒬).IsTame ∧ ∀ e : (decoFunctor δ bp).EObj, (decoratedPolyfold bp 𝒬).degIndex e = e.1.1.data.top) ∧
    (∃ P : ProperPolyfoldCoveringFunctor (decorated bp 𝒬) 𝒬.gct, P.P = (decoFunctor δ bp).proj ∧ P.S.SB = centredStructure 𝒬.construction ∧
      ∃ h' : (centredStructure 𝒬.construction).IsZhou, (centredStructure 𝒬.construction).polyfoldClass h' = 𝒬.construction.polyfoldClass 𝒬.isZhou_isEffective.2.1) ∧
    ∀ a : (buildings δ).Obj, {e : (decoFunctor δ bp).EObj | e.1 = a}.Finite ∧ {e : (decoFunctor δ bp).EObj | e.1 = a}.ncard = Nat.card (DecoClass bp a.1) ∧ 0 < Nat.card (DecoClass bp a.1) := by
  intro 𝒬
  refine ⟨⟨decorated_hcov 𝒬, decoratedPolyfold_isTame 𝒬, degIndex_decoratedPolyfold 𝒬⟩,
    ⟨decoratedCovering 𝒬 holdsForSmall_true hbp, (decoratedCovering_spec 𝒬 holdsForSmall_true hbp).1, (decoratedCovering_spec 𝒬 holdsForSmall_true hbp).2, centredStructure_buildings_class 𝒬 holdsForSmall_true⟩, fun a => ?_⟩
  have h1 := DecoClass.finite (bp := bp) le_rfl (δ.δ 0).pos (δ.δ 0).lt a.1
  have h2 := DecoClass.nonempty le_rfl (δ.δ 0).pos (δ.δ 0).lt hbp a.1
  have h3 : 0 < Nat.card (DecoClass bp a.1) := Nat.card_pos
  exact ⟨finite_of_ncard_pos (by rw [ncard_fibre]; exact h3), ncard_fibre a, h3⟩

open Ellipsoid in
/-- **An example**: over the ellipsoid `S³` with an irrational parameter there are weights and base points for which the theorem applies and the fibre over some building has at least two elements. -/
theorem exists_decorated_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) : ∃ (δ : WeightSequence (ellCJ hb)) (bp : orbits (ellSH hb) → S3) (_ : IsBase (ellSH hb) bp)
    (_ : ProperPolyfoldCoveringFunctor (decorated bp (buildingsData δ)) (buildingsData δ).gct) (a : (buildings δ).Obj), 2 ≤ {e : (decoFunctor δ bp).EObj | e.1 = a}.ncard := by
  obtain ⟨δ, bp, X, -, -, hbp, -, -, -, -, h⟩ := exists_transport_ellipsoid hb hirr
  refine ⟨δ, bp, hbp, decoratedCovering _ holdsForSmall_true hbp, ChartData.obj X.centerPt, ?_⟩
  rw [ncard_fibre]
  exact h.trans (Nat.card_congr (transport bp X.centerPt.down.2)).le

end SFT
