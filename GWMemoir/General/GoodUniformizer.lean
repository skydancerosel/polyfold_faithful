import GWMemoir.General.GoodFamilyFull
import GWMemoir.General.StableMapCategory
import GWMemoir.General.RegularityExponential
import GWMemoir.SaCoreShrink

/-!
# Good uniformizing families as uniformizers (Memoir Definition 3.9, Proposition 3.12)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, pp. 68–70; J. Fish,
H. Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Definitions 17.1.3, 19.1.2, 19.1.3.

Let `D` be good data centred at the stable map `α`, `G` its automorphism group.

* `GoodData.UniformizingDomain D`: an open `G`-invariant set of parameters around `0` on which every
  isomorphism `α_q → α_{q'}` is canonical; **`GoodData.nonempty_uniformizingDomain`**: it exists
  (`GoodData.exists_open_full`).
* **`GoodData.uniformizer`**: the good uniformizing family `q ↦ α_q`, `q ∈ O`, `(g, q) ↦ (α_q → α_{g ∗ q})`
  is a uniformizer for the category of stable maps: `O` is an M-polyfold (an sc-smooth retract), the
  finite group `G` acts by sc-smooth maps, and the functor `G ⋉ O → C` is injective on objects, full
  and faithful.  `GoodData.uniformizer_isAt`: it is a uniformizer at every `α_q`.
* `StableMapName`: the names of the objects of the families, `(α, D, q)`.
* **`goodUniformizers`**: the uniformizer construction of the good uniformizing families, for good data with sections
  within the radius of the exponential map (`GoodData.IsWithinExpRadius`);
  `hasClassUniformizers_iff`: every isomorphism class has a uniformizer if and only if every stable
  map is isomorphic to a member of a good uniformizing family (Proposition 3.10).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ}

variable (om m δ) in
/-- **The names of the objects**: `none`, or a parameter of a good uniformizing family. -/
abbrev StableMapName : Type 1 := Option (Σ (α : StableMap om m 3 (δ 0)) (D : GoodData α), D.ParSp 0)

variable [T2Space Q]

variable (om m δ) in
/-- The category of stable maps of class `(3, δ₀)`. -/
abbrev stableMaps : GroupoidalCategory.{1} := namedCategory om m (δ 0) le_rfl (StableMapName om m δ)

variable {α : StableMap om m 3 (δ 0)}

namespace GoodData

variable (D : GoodData α) (o : NodeOrder α.dom) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (hT : SmallDiskStructure.TorusConstituents α.dom)

/-! ## 1. The domains -/

/-- **The parameter set `O` of a good uniformizing family**: an open `G`-invariant neighbourhood of `0`
in the set (3.1) with the clauses (9), (10) of Definition 3.6: every isomorphism `α_q → α_{q'}` is the
canonical isomorphism of an element `g ∈ G`, `q' = g ∗ q`. -/
structure UniformizingDomain where
  W : Set (D.ParSp 0)
  isOpen : IsOpen W
  zero_mem : (0 : D.ParSp 0) ∈ W
  invariant : ∀ g : StableMap.Iso α α, ∀ p ∈ D.params o hβ, p ∈ W → D.act g p ∈ W
  canonical : ∀ q q' : D.params o hβ, q.1 ∈ W → q'.1 ∈ W → IsoCanonical hT q q'

/-- **Proposition 3.12**: such a set exists. -/
theorem nonempty_uniformizingDomain : Nonempty (D.UniformizingDomain o hβ hT) := by
  obtain ⟨O', h1, h2, h3, h4⟩ := exists_open_full (D := D) (o := o) (hβ := hβ) hT
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 h1
  exact ⟨⟨W, hW, h2, fun g p hp hpW => h3 g ⟨p, hp⟩ hpW,
    fun q q' hq hq' => h4 q hq q' hq'⟩⟩

variable {D o hβ hT} (V : D.UniformizingDomain o hβ hT)

namespace UniformizingDomain

/-- The set `O`. -/
def dom : Set (D.ParSp 0) := D.params o hβ ∩ V.W

/-- **`O` is an sc-smooth retract.** -/
theorem isScRetract : IsScRetract D.ParSp (univ ×ˢ univ) V.dom := by
  have h : IsScRetract D.ParSp (univ ×ˢ univ) (D.params o hβ) :=
    isScRetract_core_inter_prod _ D.isOpen_parOpen
  exact proposition_2_3_1_one h V.isOpen

lemma zero_mem_dom : (0 : D.ParSp 0) ∈ V.dom := ⟨D.zero_mem_params o hβ, V.zero_mem⟩

/-- The set `O` as a space of the universe of the category. -/
abbrev Space : Type 1 := ULift.{1} V.dom

/-- **The M-polyfold `O`.** -/
abbrev polyfold : MPolyfold V.Space := saUPolyR V.isScRetract ⟨0, V.zero_mem_dom⟩

/-- The group `G` in the universe of the category. -/
def Grp (_ : D.UniformizingDomain o hβ hT) : Type 1 := ULift.{1} (StableMap.Iso α α)

instance : Group V.Grp := inferInstanceAs (Group (ULift.{1} (StableMap.Iso α α)))
instance : Finite V.Grp := by
  have := finite_stableMap_automorphisms le_rfl α
  exact inferInstanceAs (Finite (ULift.{1} (StableMap.Iso α α)))
instance : TopologicalSpace V.Grp := ⊥
instance : DiscreteTopology V.Grp := ⟨rfl⟩

/-- The action `g ∗ q`. -/
instance : MulAction V.Grp V.Space where
  smul g x := ULift.up ⟨D.act g.down x.down.1, D.act_mem_params o hβ g.down x.down.2.1,
    V.invariant g.down _ x.down.2.1 x.down.2.2⟩
  one_smul x := ULift.ext _ _ (Subtype.ext (D.act_one x.down.1))
  mul_smul f g x := ULift.ext _ _ (Subtype.ext (D.act_mul f.down g.down x.down.1))

variable {V} in
/-- The parameter as an element of the set (3.1). -/
def par (x : V.Space) : D.params o hβ := ⟨x.down.1, x.down.2.1⟩

variable {V}

lemma par_smul (g : V.Grp) (x : V.Space) : par (g • x) = g.down • par x := rfl

lemma par_injective : Injective (par (V := V)) := fun _ _ h =>
  ULift.ext _ _ (Subtype.ext (congrArg (fun q : D.params o hβ => q.1) h))

/-- **`G` acts by sc-smooth maps.** -/
theorem smooth_smul (g : V.Grp) : V.polyfold.IsScSmoothMap V.polyfold fun x => g • x :=
  saC_isScSmoothOn_retract V.isScRetract ⟨0, V.zero_mem_dom⟩ V.isScRetract ⟨0, V.zero_mem_dom⟩
    isOpen_univ (isScDomain_univ D.ParSp) (D.isScSmooth_act g.down (isScDomain_univ D.ParSp))
    (fun _ _ => trivial) fun _ _ => rfl

end UniformizingDomain

open UniformizingDomain

variable {V}

/-! ## 2. The functor -/

/-- The name of the object `α_q`. -/
def name (q : D.params o hβ) : StableMapName om m δ := some ⟨α, D, q.1⟩

lemma name_injective : Injective (name (D := D) (o := o) (hβ := hβ)) := fun q q' h => by
  have h1 := Option.some.inj h
  rw [Sigma.mk.injEq] at h1
  have h2 := eq_of_heq h1.2
  rw [Sigma.mk.injEq] at h2
  exact Subtype.ext (eq_of_heq h2.2)

variable (hT) in
/-- The morphism `α_q → α_{g ∗ q}` of the category. -/
def famMor (g : StableMap.Iso α α) (q : D.params o hβ) : (stableMaps om m δ).Mor :=
  namedMor le_rfl (famIso hT g (rfl : g • q = g • q)) (name q) (name (g • q))

/-- Isomorphisms onto members which are equal as members. -/
lemma namedMor_famIso {g : StableMap.Iso α α} {q q' q'' : D.params o hβ} (h : q' = g • q) (e : q' = q'')
    (F : StableMap.Iso (fam hT q) (fam hT q''))
    (hF : ∀ ζ, F.φ.φ ζ = (famIso hT g (e ▸ h)).φ.φ ζ) :
    (namedMor le_rfl (famIso hT g h) (name q) (name q') : (stableMaps om m δ).Mor) =
      namedMor le_rfl F (name q) (name q'') := by
  subst e
  rw [stableMapIso_ext hF]

/-- **The functor `G ⋉ O → C`**, `q ↦ α_q`, `(g, q) ↦ (α_q → α_{g ∗ q})`. -/
def famFunctor : GroupoidFunctor (GroupoidStr.translation V.Grp V.Space)
    (stableMaps om m δ).toGroupoidStr where
  obj x := (fam hT (UniformizingDomain.par x), name (UniformizingDomain.par x))
  mor p := famMor hT p.1.down (UniformizingDomain.par p.2)
  src_mor _ := rfl
  tgt_mor _ := rfl
  mor_comp := by
    rintro ⟨g, x⟩ ⟨h, y⟩ (e : x = h • y)
    subst e
    have e1 : (g * h).down • UniformizingDomain.par y = g.down • (h.down • UniformizingDomain.par y) :=
      mul_smul g.down h.down (UniformizingDomain.par y)
    refine (namedMor_famIso (hT := hT) (rfl : (g * h).down • UniformizingDomain.par y = _) e1
      ((famIso hT h.down rfl).trans (famIso hT g.down rfl)) fun ζ => ?_).trans ?_
    · exact (famIso_mul hT h.down g.down rfl rfl e1.symm ζ).symm
    · refine Prod.ext ?_ rfl
      exact (GWMor.comp_mk (famIso hT g.down (rfl : g.down • (h.down • UniformizingDomain.par y) = _))
        (famIso hT h.down (rfl : h.down • UniformizingDomain.par y = _))).symm
  mor_unit x := by
    have e1 : (1 : V.Grp).down • UniformizingDomain.par x = UniformizingDomain.par x :=
      one_smul _ (UniformizingDomain.par x)
    exact namedMor_famIso (hT := hT) (rfl : (1 : V.Grp).down • UniformizingDomain.par x = _) e1 (StableMap.Iso.refl _)
      fun ζ => (famIso_one hT e1.symm ζ).symm

variable (V) in
/-- **The good uniformizing family as a uniformizer** (Definition 3.9, Proposition 3.12). -/
def uniformizer : (stableMaps om m δ).Uniformizer where
  O := V.Space
  P := V.polyfold
  G := V.Grp
  smooth_smul := smooth_smul
  functor := famFunctor
  injective_obj x x' h := par_injective (name_injective (congrArg Prod.snd h))
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' φ hs ht => ?_
    obtain ⟨⟨γ, γ', F⟩, n, n'⟩ := φ
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hs
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ht
    obtain ⟨g, h, hF⟩ := V.canonical (UniformizingDomain.par x) (UniformizingDomain.par x') x.down.2.2 x'.down.2.2 F
    refine ⟨(ULift.up g, x), rfl, par_injective h.symm, ?_⟩
    exact namedMor_famIso (hT := hT) rfl h.symm F hF
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs ht he => ?_
    obtain ⟨g, x⟩ := p
    obtain ⟨g', x'⟩ := p'
    change x = x' at hs
    subst hs
    have e1 : g.down • UniformizingDomain.par x = g'.down • UniformizingDomain.par x :=
      congrArg UniformizingDomain.par ht
    have e2 := (namedMor_famIso (hT := hT) (rfl : g.down • UniformizingDomain.par x = _) e1
      ((famIso hT g.down e1.symm)) fun _ => rfl).symm.trans he
    have e3 : famIso hT g.down e1.symm = famIso hT g'.down rfl := by
      have h1 := congrArg Prod.fst e2
      change (⟨_, _, _⟩ : GWMor om m 3 (δ 0)) = ⟨_, _, _⟩ at h1
      rw [Sigma.mk.injEq] at h1
      have h2 := eq_of_heq h1.2
      rw [Sigma.mk.injEq] at h2
      exact eq_of_heq h2.2
    refine Prod.ext (ULift.ext _ _ (famIso_injective hT e1.symm rfl fun ζ => ?_)) rfl
    rw [e3]

@[simp] lemma uniformizer_obj (x : V.Space) :
    (uniformizer V).obj x = (fam hT (UniformizingDomain.par x), name (UniformizingDomain.par x)) := rfl

/-- It is a uniformizer at each of its objects. -/
lemma uniformizer_isAt (x : V.Space) : (uniformizer V).IsAt
    (fam hT (UniformizingDomain.par x), name (UniformizingDomain.par x)) := ⟨x, rfl⟩

variable (V) in
/-- The centre of `O`. -/
def centrePt : V.Space := ULift.up ⟨0, V.zero_mem_dom⟩

/-- **It is centred at `α_0 ≅ α`.** -/
theorem uniformizer_isCentredAt : (uniformizer V).IsCentredAt
    (fam hT (zeroPar D o hβ), name (zeroPar D o hβ)) :=
  ⟨centrePt V, rfl, fun g => par_injective (smul_zeroPar g.down)⟩

end GoodData

/-! ## 3. The uniformizer construction -/

variable (om m δ) in
/-- **The uniformizer construction of the good uniformizing families** (Definition 19.1.3 of the book):
to the object `a` belong the good uniformizing families which have `a` as a member.  The sections in `U` are within the
radius of the exponential map (Definition 3.6: the maps `exp_p` are embeddings). -/
def goodUniformizers : (stableMaps om m δ).UniformizerConstruction where
  F a := {Ψ | Ψ.IsAt a ∧ ∃ (α : StableMap om m 3 (δ 0)) (D : GoodData α) (_ : D.IsWithinExpRadius)
    (o : NodeOrder α.dom) (β : ℝ → ℝ) (hβ : IsCutoff β) (hT : SmallDiskStructure.TorusConstituents α.dom)
    (V : D.UniformizingDomain o hβ hT), Ψ = GoodData.uniformizer V}
  isAt _ _ h := h.1

/-- `γ` is isomorphic to a member of a good uniformizing family. -/
def InGoodFamily (γ : StableMap om m 3 (δ 0)) : Prop :=
  ∃ (α : StableMap om m 3 (δ 0)) (D : GoodData α) (_ : D.IsWithinExpRadius) (o : NodeOrder α.dom) (β : ℝ → ℝ)
    (hβ : IsCutoff β) (hT : SmallDiskStructure.TorusConstituents α.dom)
    (V : D.UniformizingDomain o hβ hT) (x : V.Space),
    Nonempty (StableMap.Iso γ (GoodData.fam hT (GoodData.UniformizingDomain.par x)))

/-- **Every class has a uniformizer if and only if every stable map is isomorphic to a member of a good
uniformizing family** (the statement of Proposition 3.10). -/
theorem hasClassUniformizers_iff :
    (goodUniformizers om m δ).HasClassUniformizers ↔ ∀ γ : StableMap om m 3 (δ 0), InGoodFamily γ := by
  constructor
  · intro h γ
    obtain ⟨a, ha, Ψ, ⟨x, hx⟩, α, D, hR, o, β, hβ, hT, V, rfl⟩ := h ((stableMaps om m δ).π (γ, none))
    obtain ⟨F⟩ := (namedCategory_π_eq_iff le_rfl _ _).1 ha
    have hx' : (GoodData.fam hT (GoodData.UniformizingDomain.par x),
      GoodData.name (GoodData.UniformizingDomain.par x)) = a := hx
    subst hx'
    exact ⟨α, D, hR, o, β, hβ, hT, V, x, ⟨F.symm⟩⟩
  · intro h z
    obtain ⟨⟨γ, n⟩, rfl⟩ := (stableMaps om m δ).toGroupoidStr.surjective_π z
    obtain ⟨α, D, hR, o, β, hβ, hT, V, x, ⟨F⟩⟩ := h γ
    exact ⟨(GoodData.fam hT (GoodData.UniformizingDomain.par x),
        GoodData.name (GoodData.UniformizingDomain.par x)),
      (namedCategory_π_eq_iff le_rfl _ _).2 ⟨F.symm⟩, _, GoodData.uniformizer_isAt x,
      α, D, hR, o, β, hβ, hT, V, rfl⟩

end GWMemoir.General
